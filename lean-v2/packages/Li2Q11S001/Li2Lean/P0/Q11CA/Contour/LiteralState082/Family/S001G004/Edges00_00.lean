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
def q11EdgeS001G004082P00U : Rat := ((673729197709321239111 : Rat) / 312864323564914445000)
def q11EdgeS001G004082P00LogArgument : Rat := ((454508078473160617505890917987964436070321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082P00AtanArgument : Rat := ((224576399236440413037 : Rat) / 8144845862500000000)
theorem q11EdgeS001G004082P00U_exact : q11EdgeS001G004082X - pinnedEdge 0 = q11EdgeS001G004082P00U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (8 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (673729197709321239111 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 0) = N3.frac (673729197709321239111) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P00U = N3.frac (673729197709321239111) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (673729197709321239111 : Int) * 312864323564914445000 = (673729197709321239111 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 0) = q11EdgeS001G004082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P00LogArgument_exact : q11EdgeS001G004082P00U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P00LogArgument := by
  have hBridge1 : q11EdgeS001G004082P00U = N3.frac (673729197709321239111) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (673729197709321239111 : Int) * (673729197709321239111 : Int) * (97884084959731480094819800169658025000000 : Int) = (453911031846045667185734667987964436070321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082P00U * q11EdgeS001G004082P00U) = N3.frac (453911031846045667185734667987964436070321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00U ^ 2) = (q11EdgeS001G004082P00U * q11EdgeS001G004082P00U) := pow_two q11EdgeS001G004082P00U
  have hBridge8 : (q11EdgeS001G004082P00U ^ 2) = N3.frac (453911031846045667185734667987964436070321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((453911031846045667185734667987964436070321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (454508078473160617505890917987964436070321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P00U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (454508078473160617505890917987964436070321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P00LogArgument = N3.frac (454508078473160617505890917987964436070321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (454508078473160617505890917987964436070321 : Int) * 97884084959731480094819800169658025000000 = (454508078473160617505890917987964436070321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082P00U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P00AtanArgument_exact : q11EdgeS001G004082P00U / q11EdgeS001G004082Y = q11EdgeS001G004082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P00U = N3.frac (673729197709321239111) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (673729197709321239111 : Int) * 62572864712982889 * (8144845862500000000 : Int) = (224576399236440413037 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P00U / q11EdgeS001G004082Y) = N3.frac (224576399236440413037) (8144845862500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P00AtanArgument = N3.frac (224576399236440413037) (8144845862500000000) := rfl
  have hInt10 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (224576399236440413037 : Int) * 8144845862500000000 = (224576399236440413037 : Int) * 8144845862500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P00U / q11EdgeS001G004082Y) = q11EdgeS001G004082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P00LogK : Int := 2
def q11EdgeS001G004082P00LogDown : Rat := ((638174374063 : Rat) / 549755813888)
def q11EdgeS001G004082P00LogUp : Rat := ((1276348748127 : Rat) / 1099511627776)
def q11EdgeS001G004082P00LogY : Rat := ((88418560175 : Rat) / 1187930187951)
theorem q11EdgeS001G004082P00LogK_exact : logRed q11EdgeS001G004082P00LogArgument = q11EdgeS001G004082P00LogK := by
  have hBridge1 : q11EdgeS001G004082P00LogArgument = N3.frac (454508078473160617505890917987964436070321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7364035295255393729210765113072088624081 : Int) * 454508078473160617505890917987964436070321 + (-34193643769893649569423451317762205932938 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P00LogArgument.num = (454508078473160617505890917987964436070321 : Int) ∧ q11EdgeS001G004082P00LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (7364035295255393729210765113072088624081) (-34193643769893649569423451317762205932938) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 454508078473160617505890917987964436070321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (454508078473160617505890917987964436070321 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 454508078473160617505890917987964436070321 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (454508078473160617505890917987964436070321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (454508078473160617505890917987964436070321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P00LogArgument / pow2z (2 : Int)) = N3.frac (454508078473160617505890917987964436070321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (391536339838925920379279200678632100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391536339838925920379279200678632099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (454508078473160617505890917987964436070321 : Int) * 3 ≤ (4 : Int) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202621123936221828999444048750635091789037 rfl
  have hBridge42 : (q11EdgeS001G004082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (391536339838925920379279200678632100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391536339838925920379279200678632099999999 rfl
  have hInt45 : (2 : Int) * 391536339838925920379279200678632100000000 ≤ (454508078473160617505890917987964436070321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580451555741630011759114352606629108210963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G004082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 454508078473160617505890917987964436070321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G004082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G004082P00LogDown_exact : rdn (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK) = q11EdgeS001G004082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogArgument = N3.frac (454508078473160617505890917987964436070321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454508078473160617505890917987964436070321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (454508078473160617505890917987964436070321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK) = N3.frac (454508078473160617505890917987964436070321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391536339838925920379279200678632100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1276348748126 : Int) * 391536339838925920379279200678632100000000 ≤ (454508078473160617505890917987964436070321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117576320854085609639685407358086912836096 rfl
  have hInt18 : (454508078473160617505890917987964436070321 : Int) * 1099511627776 < ((1276348748126 : Int)+1) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273960018984840310739593793320545187163903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK)) = N3.frac (1276348748126) 1099511627776 := root129_rdn_cert (1276348748126 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P00LogDown = N3.frac (638174374063) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276348748126 : Int) * 549755813888 = (638174374063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK)) = q11EdgeS001G004082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P00LogUp_exact : rup (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK) = q11EdgeS001G004082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogArgument = N3.frac (454508078473160617505890917987964436070321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (454508078473160617505890917987964436070321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (454508078473160617505890917987964436070321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK) = N3.frac (454508078473160617505890917987964436070321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391536339838925920379279200678632100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1276348748127 : Int)-1) * 391536339838925920379279200678632100000000 < (454508078473160617505890917987964436070321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117576320854085609639685407358086912836095 rfl
  have hInt18 : (454508078473160617505890917987964436070321 : Int) * 1099511627776 ≤ (1276348748127 : Int) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273960018984840310739593793320545187163904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK)) = N3.frac (1276348748127) 1099511627776 := root129_rup_cert (1276348748127 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P00LogUp = N3.frac (1276348748127) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1276348748127 : Int) * 1099511627776 = (1276348748127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P00LogArgument / pow2z q11EdgeS001G004082P00LogK)) = q11EdgeS001G004082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P00LogY_exact : logCoordinate q11EdgeS001G004082P00LogDown = q11EdgeS001G004082P00LogY := by
  have hBridge1 : q11EdgeS001G004082P00LogDown = N3.frac (638174374063) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((638174374063 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (88418560175 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P00LogDown - (1 : Rat)) = N3.frac (88418560175) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((638174374063 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1187930187951 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P00LogDown + (1 : Rat)) = N3.frac (1187930187951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (88418560175 : Int) * 549755813888 * (1187930187951 : Int) = (88418560175 : Int) * 549755813888 * (1187930187951 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P00LogDown - (1 : Rat)) / (q11EdgeS001G004082P00LogDown + (1 : Rat))) = N3.frac (88418560175) (1187930187951) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P00LogDown = ((q11EdgeS001G004082P00LogDown - (1 : Rat)) / (q11EdgeS001G004082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P00LogDown = N3.frac (88418560175) (1187930187951) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt23 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88418560175 : Int) * 1187930187951 = (88418560175 : Int) * 1187930187951 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P00LogDown = q11EdgeS001G004082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P00LogH0 : Rat := ((13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044 : Rat) / 13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669)
def q11EdgeS001G004082P00LogH1 : Rat := ((3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023 : Rat) / 9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069)
def q11EdgeS001G004082P00LogH2 : Rat := ((6583318442551249457360014747207119392275140971280650941638551277291957344 : Rat) / 32786292025990908400049111021029422398054553665062624952432015945838177345)
def q11EdgeS001G004082P00LogH3 : Rat := ((666681114174894703197267674022263196093599999767 : Rat) / 4646655343562034328686366799545115464790808005869)
def q11EdgeS001G004082P00LogH4 : Rat := ((52502761016663504732788 : Rat) / 470392710481766061859467)
def q11EdgeS001G004082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P00LogP1 : Rat := ((7817841783420096030625 : Rat) / 1411178131445298185578401)
def q11EdgeS001G004082P00LogP2 : Rat := ((61118650150589107691361625883696880937890625 : Rat) / 1991423718669443283722728628376478056338917716801)
def q11EdgeS001G004082P00LogP3 : Rat := ((477815936893510470499634129642881450938204873591685453722900390625 : Rat) / 2810253602227792148575638087516807634118961742719653567351315652500415201)
def q11EdgeS001G004082P00LogP4 : Rat := ((3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625 : Rat) / 3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601)
def q11EdgeS001G004082P00LogP5 : Rat := ((29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625 : Rat) / 5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001)
def q11EdgeS001G004082P00LogP6 : Rat := ((228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625 : Rat) / 7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401)
theorem q11EdgeS001G004082P00LogH6_exact : hsum (q11EdgeS001G004082P00LogY ^ 2) 6 0 = q11EdgeS001G004082P00LogH6 := by
  have hBridge1 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt2 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge6 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge8 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P00LogH5_exact : hsum (q11EdgeS001G004082P00LogY ^ 2) 5 1 = q11EdgeS001G004082P00LogH5 := by
  have hBridge1 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt2 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge6 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge8 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7817841783420096030625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1411178131445298185578401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH6)) = q11EdgeS001G004082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 5 0 q11EdgeS001G004082P00LogH6 q11EdgeS001G004082P00LogH5 q11EdgeS001G004082P00LogH6_exact hBridge32
theorem q11EdgeS001G004082P00LogH4_exact : hsum (q11EdgeS001G004082P00LogY ^ 2) 4 2 = q11EdgeS001G004082P00LogH4 := by
  have hBridge1 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt2 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge6 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge8 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogH4 = N3.frac (52502761016663504732788) (470392710481766061859467) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7817841783420096030625 : Int) * (1 : Int) * (1411178131445298185578401 : Int) = (710712889401826911875 : Int) * 1411178131445298185578401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH5) = N3.frac (710712889401826911875) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470392710481766061859467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1411178131445298185578401 + (710712889401826911875 : Int) * 9) * (470392710481766061859467 : Int) = (52502761016663504732788 : Int) * 9 * 1411178131445298185578401 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH5)) = N3.frac (52502761016663504732788) (470392710481766061859467) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470392710481766061859467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470392710481766061859467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52502761016663504732788 : Int) * 470392710481766061859467 = (52502761016663504732788 : Int) * 470392710481766061859467 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH5)) = q11EdgeS001G004082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 4 1 q11EdgeS001G004082P00LogH5 q11EdgeS001G004082P00LogH4 q11EdgeS001G004082P00LogH5_exact hBridge32
theorem q11EdgeS001G004082P00LogH3_exact : hsum (q11EdgeS001G004082P00LogY ^ 2) 3 3 = q11EdgeS001G004082P00LogH3 := by
  have hBridge1 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt2 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge6 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge8 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogH3 = N3.frac (666681114174894703197267674022263196093599999767) (4646655343562034328686366799545115464790808005869) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P00LogH4 = N3.frac (52502761016663504732788) (470392710481766061859467) := rfl
  have hInt19 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470392710481766061859467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663807906223147761240909542792159352112972572267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7817841783420096030625 : Int) * (52502761016663504732788 : Int) * (663807906223147761240909542792159352112972572267 : Int) = (410458278820991708051161604300549140089632500 : Int) * 1411178131445298185578401 * 470392710481766061859467 := rfl
  have hBridge23 : ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH4) = N3.frac (410458278820991708051161604300549140089632500) (663807906223147761240909542792159352112972572267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (663807906223147761240909542792159352112972572267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4646655343562034328686366799545115464790808005869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 663807906223147761240909542792159352112972572267 + (410458278820991708051161604300549140089632500 : Int) * 7) * (4646655343562034328686366799545115464790808005869 : Int) = (666681114174894703197267674022263196093599999767 : Int) * 7 * 663807906223147761240909542792159352112972572267 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH4)) = N3.frac (666681114174894703197267674022263196093599999767) (4646655343562034328686366799545115464790808005869) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4646655343562034328686366799545115464790808005869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4646655343562034328686366799545115464790808005869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (666681114174894703197267674022263196093599999767 : Int) * 4646655343562034328686366799545115464790808005869 = (666681114174894703197267674022263196093599999767 : Int) * 4646655343562034328686366799545115464790808005869 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH4)) = q11EdgeS001G004082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 3 2 q11EdgeS001G004082P00LogH4 q11EdgeS001G004082P00LogH3 q11EdgeS001G004082P00LogH4_exact hBridge32
theorem q11EdgeS001G004082P00LogH2_exact : hsum (q11EdgeS001G004082P00LogY ^ 2) 2 4 = q11EdgeS001G004082P00LogH2 := by
  have hBridge1 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt2 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge6 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge8 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogH2 = N3.frac (6583318442551249457360014747207119392275140971280650941638551277291957344) (32786292025990908400049111021029422398054553665062624952432015945838177345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P00LogH3 = N3.frac (666681114174894703197267674022263196093599999767) (4646655343562034328686366799545115464790808005869) := rfl
  have hInt19 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4646655343562034328686366799545115464790808005869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6557258405198181680009822204205884479610910733012524990486403189167635469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7817841783420096030625 : Int) * (666681114174894703197267674022263196093599999767 : Int) * (6557258405198181680009822204205884479610910733012524990486403189167635469 : Int) = (5212007470613555470038508600246982532846047653625190230429617624864375 : Int) * 1411178131445298185578401 * 4646655343562034328686366799545115464790808005869 := rfl
  have hBridge23 : ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH3) = N3.frac (5212007470613555470038508600246982532846047653625190230429617624864375) (6557258405198181680009822204205884479610910733012524990486403189167635469) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6557258405198181680009822204205884479610910733012524990486403189167635469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32786292025990908400049111021029422398054553665062624952432015945838177345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6557258405198181680009822204205884479610910733012524990486403189167635469 + (5212007470613555470038508600246982532846047653625190230429617624864375 : Int) * 5) * (32786292025990908400049111021029422398054553665062624952432015945838177345 : Int) = (6583318442551249457360014747207119392275140971280650941638551277291957344 : Int) * 5 * 6557258405198181680009822204205884479610910733012524990486403189167635469 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH3)) = N3.frac (6583318442551249457360014747207119392275140971280650941638551277291957344) (32786292025990908400049111021029422398054553665062624952432015945838177345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32786292025990908400049111021029422398054553665062624952432015945838177345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32786292025990908400049111021029422398054553665062624952432015945838177345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6583318442551249457360014747207119392275140971280650941638551277291957344 : Int) * 32786292025990908400049111021029422398054553665062624952432015945838177345 = (6583318442551249457360014747207119392275140971280650941638551277291957344 : Int) * 32786292025990908400049111021029422398054553665062624952432015945838177345 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH3)) = q11EdgeS001G004082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 2 3 q11EdgeS001G004082P00LogH3 q11EdgeS001G004082P00LogH2 q11EdgeS001G004082P00LogH3_exact hBridge32
theorem q11EdgeS001G004082P00LogH1_exact : hsum (q11EdgeS001G004082P00LogY ^ 2) 1 5 = q11EdgeS001G004082P00LogH1 := by
  have hBridge1 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt2 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge6 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge8 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogH1 = N3.frac (3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023) (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P00LogH2 = N3.frac (6583318442551249457360014747207119392275140971280650941638551277291957344) (32786292025990908400049111021029422398054553665062624952432015945838177345) := rfl
  have hInt19 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32786292025990908400049111021029422398054553665062624952432015945838177345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7817841783420096030625 : Int) * (6583318442551249457360014747207119392275140971280650941638551277291957344 : Int) * (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) = (10293468398747453814532267431876625585378267635785664992175493848529921427768555866290243532000 : Int) * 1411178131445298185578401 * 32786292025990908400049111021029422398054553665062624952432015945838177345 := rfl
  have hBridge23 : ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH2) = N3.frac (10293468398747453814532267431876625585378267635785664992175493848529921427768555866290243532000) (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 + (10293468398747453814532267431876625585378267635785664992175493848529921427768555866290243532000 : Int) * 3) * (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) = (3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023 : Int) * 3 * 9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH2)) = N3.frac (3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023) (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023 : Int) * 9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 = (3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023 : Int) * 9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH2)) = q11EdgeS001G004082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 1 4 q11EdgeS001G004082P00LogH2 q11EdgeS001G004082P00LogH1 q11EdgeS001G004082P00LogH2_exact hBridge32
theorem q11EdgeS001G004082P00LogH0_exact : hsum (q11EdgeS001G004082P00LogY ^ 2) 0 6 = q11EdgeS001G004082P00LogH0 := by
  have hBridge1 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt2 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge6 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge8 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P00LogH0 = N3.frac (13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044) (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P00LogH1 = N3.frac (3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023) (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069) := rfl
  have hInt19 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7817841783420096030625 : Int) * (3094780022949262779813922482767616122500102772051035951713616351454509368484306644234648006167023 : Int) * (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) = (24194500573906550252374543850473649012907870370490760397435079755667135560711690194039279932758483754606845883073079375 : Int) * 1411178131445298185578401 * 9253459663651545977998170646007218490744173513245750860164322572817938341169614265105073287905069 := rfl
  have hBridge23 : ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH1) = N3.frac (24194500573906550252374543850473649012907870370490760397435079755667135560711690194039279932758483754606845883073079375) (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 + (24194500573906550252374543850473649012907870370490760397435079755667135560711690194039279932758483754606845883073079375 : Int) * 1) * (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) = (13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044 : Int) * 1 * 13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH1)) = N3.frac (13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044) (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044 : Int) * 13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 = (13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044 : Int) * 13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P00LogY ^ 2) * q11EdgeS001G004082P00LogH1)) = q11EdgeS001G004082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 0 5 q11EdgeS001G004082P00LogH1 q11EdgeS001G004082P00LogH0 q11EdgeS001G004082P00LogH1_exact hBridge32
theorem q11EdgeS001G004082P00LogP0_exact : (q11EdgeS001G004082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P00LogP0 := by
  have hBridge1 : q11EdgeS001G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P00LogP1_exact : (q11EdgeS001G004082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P00LogP1 := by
  have hBridge1 : q11EdgeS001G004082P00LogP1 = N3.frac (7817841783420096030625) (1411178131445298185578401) := rfl
  have hBridge2 : q11EdgeS001G004082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt4 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge8 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge10 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7817841783420096030625 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1 * 1411178131445298185578401 := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogP0 * (q11EdgeS001G004082P00LogY ^ 2)) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7817841783420096030625 : Int) * 1411178131445298185578401 = (7817841783420096030625 : Int) * 1411178131445298185578401 := rfl
  have hBridge19 : (q11EdgeS001G004082P00LogP0 * (q11EdgeS001G004082P00LogY ^ 2)) = q11EdgeS001G004082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 0 q11EdgeS001G004082P00LogP0 q11EdgeS001G004082P00LogP1 q11EdgeS001G004082P00LogP0_exact hBridge19
theorem q11EdgeS001G004082P00LogP2_exact : (q11EdgeS001G004082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P00LogP2 := by
  have hBridge1 : q11EdgeS001G004082P00LogP2 = N3.frac (61118650150589107691361625883696880937890625) (1991423718669443283722728628376478056338917716801) := rfl
  have hBridge2 : q11EdgeS001G004082P00LogP1 = N3.frac (7817841783420096030625) (1411178131445298185578401) := rfl
  have hBridge3 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt4 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge8 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge10 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge9.trans hBridge8
  have hInt11 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1991423718669443283722728628376478056338917716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7817841783420096030625 : Int) * (7817841783420096030625 : Int) * (1991423718669443283722728628376478056338917716801 : Int) = (61118650150589107691361625883696880937890625 : Int) * 1411178131445298185578401 * 1411178131445298185578401 := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogP1 * (q11EdgeS001G004082P00LogY ^ 2)) = N3.frac (61118650150589107691361625883696880937890625) (1991423718669443283722728628376478056338917716801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1991423718669443283722728628376478056338917716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1991423718669443283722728628376478056338917716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61118650150589107691361625883696880937890625 : Int) * 1991423718669443283722728628376478056338917716801 = (61118650150589107691361625883696880937890625 : Int) * 1991423718669443283722728628376478056338917716801 := rfl
  have hBridge19 : (q11EdgeS001G004082P00LogP1 * (q11EdgeS001G004082P00LogY ^ 2)) = q11EdgeS001G004082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 1 q11EdgeS001G004082P00LogP1 q11EdgeS001G004082P00LogP2 q11EdgeS001G004082P00LogP1_exact hBridge19
theorem q11EdgeS001G004082P00LogP3_exact : (q11EdgeS001G004082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P00LogP3 := by
  have hBridge1 : q11EdgeS001G004082P00LogP3 = N3.frac (477815936893510470499634129642881450938204873591685453722900390625) (2810253602227792148575638087516807634118961742719653567351315652500415201) := rfl
  have hBridge2 : q11EdgeS001G004082P00LogP2 = N3.frac (61118650150589107691361625883696880937890625) (1991423718669443283722728628376478056338917716801) := rfl
  have hBridge3 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt4 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge8 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge10 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge9.trans hBridge8
  have hInt11 : (1991423718669443283722728628376478056338917716801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2810253602227792148575638087516807634118961742719653567351315652500415201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61118650150589107691361625883696880937890625 : Int) * (7817841783420096030625 : Int) * (2810253602227792148575638087516807634118961742719653567351315652500415201 : Int) = (477815936893510470499634129642881450938204873591685453722900390625 : Int) * 1991423718669443283722728628376478056338917716801 * 1411178131445298185578401 := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogP2 * (q11EdgeS001G004082P00LogY ^ 2)) = N3.frac (477815936893510470499634129642881450938204873591685453722900390625) (2810253602227792148575638087516807634118961742719653567351315652500415201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2810253602227792148575638087516807634118961742719653567351315652500415201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2810253602227792148575638087516807634118961742719653567351315652500415201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (477815936893510470499634129642881450938204873591685453722900390625 : Int) * 2810253602227792148575638087516807634118961742719653567351315652500415201 = (477815936893510470499634129642881450938204873591685453722900390625 : Int) * 2810253602227792148575638087516807634118961742719653567351315652500415201 := rfl
  have hBridge19 : (q11EdgeS001G004082P00LogP2 * (q11EdgeS001G004082P00LogY ^ 2)) = q11EdgeS001G004082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 2 q11EdgeS001G004082P00LogP2 q11EdgeS001G004082P00LogP3 q11EdgeS001G004082P00LogP2_exact hBridge19
theorem q11EdgeS001G004082P00LogP4_exact : (q11EdgeS001G004082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P00LogP4 := by
  have hBridge1 : q11EdgeS001G004082P00LogP4 = N3.frac (3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625) (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601) := rfl
  have hBridge2 : q11EdgeS001G004082P00LogP3 = N3.frac (477815936893510470499634129642881450938204873591685453722900390625) (2810253602227792148575638087516807634118961742719653567351315652500415201) := rfl
  have hBridge3 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt4 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge8 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge10 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge9.trans hBridge8
  have hInt11 : (2810253602227792148575638087516807634118961742719653567351315652500415201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (477815936893510470499634129642881450938204873591685453722900390625 : Int) * (7817841783420096030625 : Int) * (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 : Int) = (3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625 : Int) * 2810253602227792148575638087516807634118961742719653567351315652500415201 * 1411178131445298185578401 := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogP3 * (q11EdgeS001G004082P00LogY ^ 2)) = N3.frac (3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625) (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625 : Int) * 3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 = (3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625 : Int) * 3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 := rfl
  have hBridge19 : (q11EdgeS001G004082P00LogP3 * (q11EdgeS001G004082P00LogY ^ 2)) = q11EdgeS001G004082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 3 q11EdgeS001G004082P00LogP3 q11EdgeS001G004082P00LogP4 q11EdgeS001G004082P00LogP3_exact hBridge19
theorem q11EdgeS001G004082P00LogP5_exact : (q11EdgeS001G004082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P00LogP5 := by
  have hBridge1 : q11EdgeS001G004082P00LogP5 = N3.frac (29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625) (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001) := rfl
  have hBridge2 : q11EdgeS001G004082P00LogP4 = N3.frac (3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625) (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601) := rfl
  have hBridge3 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt4 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge8 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge10 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge9.trans hBridge8
  have hInt11 : (3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3735489396230105956278357826913729934038113758105892371067100523887689067138824462890625 : Int) * (7817841783420096030625 : Int) * (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 : Int) = (29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625 : Int) * 3965768427279233990570644562574522210318931505676750368641852531207687860501263256473602837673601 * 1411178131445298185578401 := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogP4 * (q11EdgeS001G004082P00LogY ^ 2)) = N3.frac (29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625) (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625 : Int) * 5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 = (29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625 : Int) * 5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 := rfl
  have hBridge19 : (q11EdgeS001G004082P00LogP4 * (q11EdgeS001G004082P00LogY ^ 2)) = q11EdgeS001G004082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 4 q11EdgeS001G004082P00LogP4 q11EdgeS001G004082P00LogP5 q11EdgeS001G004082P00LogP4_exact hBridge19
theorem q11EdgeS001G004082P00LogP6_exact : (q11EdgeS001G004082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P00LogP6 := by
  have hBridge1 : q11EdgeS001G004082P00LogP6 = N3.frac (228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625) (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401) := rfl
  have hBridge2 : q11EdgeS001G004082P00LogP5 = N3.frac (29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625) (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001) := rfl
  have hBridge3 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hInt4 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge8 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge10 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge9.trans hBridge8
  have hInt11 : (5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29203465083370429295308162349226947735380858392230054984271805575819123714003270317898090366673374176025390625 : Int) * (7817841783420096030625 : Int) * (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 : Int) = (228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625 : Int) * 5596405678952668323016705625577378158350463729232807166961424901036520064970816813640196087821204660054223502627433492001 * 1411178131445298185578401 := rfl
  have hBridge15 : (q11EdgeS001G004082P00LogP5 * (q11EdgeS001G004082P00LogY ^ 2)) = N3.frac (228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625) (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625 : Int) * 7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 = (228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625 : Int) * 7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 := rfl
  have hBridge19 : (q11EdgeS001G004082P00LogP5 * (q11EdgeS001G004082P00LogY ^ 2)) = q11EdgeS001G004082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00LogY ^ 2) 5 q11EdgeS001G004082P00LogP5 q11EdgeS001G004082P00LogP6 q11EdgeS001G004082P00LogP5_exact hBridge19
def q11EdgeS001G004082P00LogPositive : QI := ⟨((1688225025187 : Rat) / 1099511627776), ((1688225025189 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082P00LogPositive_exact : logPos q11EdgeS001G004082P00LogArgument q11EdgeS001G004082P00LogK = q11EdgeS001G004082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P00LogArgument q11EdgeS001G004082P00LogK q11EdgeS001G004082P00LogDown q11EdgeS001G004082P00LogUp q11EdgeS001G004082P00LogY q11EdgeS001G004082P00LogH0 q11EdgeS001G004082P00LogP6 q11EdgeS001G004082P00LogPositive
    q11EdgeS001G004082P00LogDown_exact q11EdgeS001G004082P00LogUp_exact q11EdgeS001G004082P00LogY_exact q11EdgeS001G004082P00LogH0_exact q11EdgeS001G004082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P00LogDown = N3.frac (638174374063) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G004082P00LogUp = N3.frac (1276348748127) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P00LogY = N3.frac (88418560175) (1187930187951) := rfl
  have hBridge7 : q11EdgeS001G004082P00LogH0 = N3.frac (13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044) (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669) := rfl
  have hBridge8 : q11EdgeS001G004082P00LogP6 = N3.frac (228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625) (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (638174374063 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 638174374062 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1187930187951 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1187930187950 rfl
  have hInt15 : (0 : Int) * 1187930187951 ≤ (88418560175 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88418560175 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G004082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88418560175 : Int) * (13082474418130132637291354336864356018497323238580374149974093182174213953825950922021163484848902690547795018680417894044 : Int) * (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 : Int) = (1156733551577337243571077062441288283434128987846844693353498832719127973809684513075324976208625403326919617572759778658676188097700 : Int) * 1187930187951 * 13058279917556226087038979793013882369484415368209883389576658102418546818265239231827124204916144206793188172797344814669 := rfl
  have hBridge21 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0) = N3.frac (1156733551577337243571077062441288283434128987846844693353498832719127973809684513075324976208625403326919617572759778658676188097700) (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1156733551577337243571077062441288283434128987846844693353498832719127973809684513075324976208625403326919617572759778658676188097700 : Int) * (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 : Int) = (2313467103154674487142154124882576566868257975693689386706997665438255947619369026150649952417250806653839235145519557317352376195400 : Int) * 1 * 15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) = N3.frac (2313467103154674487142154124882576566868257975693689386706997665438255947619369026150649952417250806653839235145519557317352376195400) (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9381708724471287718554423061068120025877148693133361897599851045426212641655747413272784360133410861626382643740250614492490780808716358115957448739363738351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88418560175 : Int) * (228308069549423180373527099518195044694291017938100157887608594900209202150284265245125965193306765003231530974245131015777587890625 : Int) * (9381708724471287718554423061068120025877148693133361897599851045426212641655747413272784360133410861626382643740250614492490780808716358115957448739363738351 : Int) = (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375 : Int) * 1187930187951 * 7897525308834281816135901472737705355831311069913728078459795586296475719652537968448158268865687431120995578121615508453136423470467477391870401 := rfl
  have hBridge31 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) = N3.frac (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375) (9381708724471287718554423061068120025877148693133361897599851045426212641655747413272784360133410861626382643740250614492490780808716358115957448739363738351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1187930187951 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (88418560175 : Int) * (88418560175 : Int) * (1411178131445298185578401 : Int) = (7817841783420096030625 : Int) * 1187930187951 * 1187930187951 := rfl
  have hBridge36 : (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) = N3.frac (7817841783420096030625) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G004082P00LogY ^ 2) = (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogY) := pow_two q11EdgeS001G004082P00LogY
  have hBridge38 : (q11EdgeS001G004082P00LogY ^ 2) = N3.frac (7817841783420096030625) (1411178131445298185578401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1411178131445298185578401 - (7817841783420096030625 : Int) * 1) * (1411178131445298185578401 : Int) = (1403360289661878089547776 : Int) * 1 * 1411178131445298185578401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2)) = N3.frac (1403360289661878089547776) (1411178131445298185578401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9381708724471287718554423061068120025877148693133361897599851045426212641655747413272784360133410861626382643740250614492490780808716358115957448739363738351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1411178131445298185578401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9329734623660265078410247987251504503322865167627941029126720456204813431226687072753005747037035501195185071352771249618484164288380458994817525475994238976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1403360289661878089547776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375 : Int) * 1411178131445298185578401 * (9329734623660265078410247987251504503322865167627941029126720456204813431226687072753005747037035501195185071352771249618484164288380458994817525475994238976 : Int) = (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375 : Int) * 9381708724471287718554423061068120025877148693133361897599851045426212641655747413272784360133410861626382643740250614492490780808716358115957448739363738351 * (1403360289661878089547776 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))) = N3.frac (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375) (9329734623660265078410247987251504503322865167627941029126720456204813431226687072753005747037035501195185071352771249618484164288380458994817525475994238976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9329734623660265078410247987251504503322865167627941029126720456204813431226687072753005747037035501195185071352771249618484164288380458994817525475994238976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375 : Int) * (4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 : Int) = (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375 : Int) * 1 * 9329734623660265078410247987251504503322865167627941029126720456204813431226687072753005747037035501195185071352771249618484164288380458994817525475994238976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2)))) = N3.frac (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375) (4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G004082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G004082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G004082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G004082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1276348748127 : Int) * 549755813888 - (638174374063 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G004082P00LogUp - q11EdgeS001G004082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1276348748126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (638174374063 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1276348748126 : Int) = (1 : Int) * 1099511627776 * (638174374063 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G004082P00LogUp - q11EdgeS001G004082P00LogDown) / q11EdgeS001G004082P00LogDown) = N3.frac (1) (1276348748126) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2313467103154674487142154124882576566868257975693689386706997665438255947619369026150649952417250806653839235145519557317352376195400 : Int) * 4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 - (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375 : Int) * 15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219) * (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) = (4869941796009413672971074404152897859907810925429541894720069542035180752641404469315861357168560544521724116857667577845138560942787379166530421674951129975 : Int) * 15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 * 4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) = N3.frac (4869941796009413672971074404152897859907810925429541894720069542035180752641404469315861357168560544521724116857667577845138560942787379166530421674951129975) (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G004082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4869941796009413672971074404152897859907810925429541894720069542035180752641404469315861357168560544521724116857667577845138560942787379166530421674951129975 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416) * (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 : Int) = (23907707473920688523009532251993157611061734863397368753484369111311376831375213930976467107529531807091261278194252902258150206707538482011259671483270235913749949552478947 : Int) * 32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) + ((q11EdgeS001G004082P00LogK : Rat) * L2.lo)) = N3.frac (23907707473920688523009532251993157611061734863397368753484369111311376831375213930976467107529531807091261278194252902258150206707538482011259671483270235913749949552478947) (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2313467103154674487142154124882576566868257975693689386706997665438255947619369026150649952417250806653839235145519557317352376195400 : Int) * 4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 + (20186670785893758610396584825742742066688984848521913235362521435031345460413648699931831278899349708672811190903669491919289529323577880859375 : Int) * 15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219) * (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) = (4869941796009696286362076916773443412095371323818475540507948848820475827941494908152307148250359590159628707753588997201811212315674249219940951765283161225 : Int) * 15512324916779336440186464550578272359933826775322919645395592413928531329490118680434374517885856625770051837097660091123500431853219 * 4664867311830132539205123993625752251661432583813970514563360228102406715613343536376502873518517750597592535676385624809242082144190229497408762737997119488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) = N3.frac (4869941796009696286362076916773443412095371323818475540507948848820475827941494908152307148250359590159628707753588997201811212315674249219940951765283161225) (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1276348748126 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4869941796009696286362076916773443412095371323818475540507948848820475827941494908152307148250359590159628707753588997201811212315674249219940951765283161225 : Int) * 1276348748126 + (1 : Int) * 32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416) * (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) = (4869941796035280258791834294690569271443824578605328606770019023431500462719236503137832188924007326592986347920741874049129933461082177892651909439776277641 : Int) * 32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 * 1276348748126 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) + ((q11EdgeS001G004082P00LogUp - q11EdgeS001G004082P00LogDown) / q11EdgeS001G004082P00LogDown)) = N3.frac (4869941796035280258791834294690569271443824578605328606770019023431500462719236503137832188924007326592986347920741874049129933461082177892651909439776277641) (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G004082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4869941796035280258791834294690569271443824578605328606770019023431500462719236503137832188924007326592986347920741874049129933461082177892651909439776277641 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416) * (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 : Int) = (23907707473933022672315861994855522030562508001961739501800757020995422287919002400775224911338713779394906064691528037638112015874334306764759120695746876080492142144304413 : Int) * 32654071182810927774435867955380265761630028086697793601943521596716847009293404754635520114629624254183147749734699373664694575009331606481861339165979836416 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) + ((q11EdgeS001G004082P00LogUp - q11EdgeS001G004082P00LogDown) / q11EdgeS001G004082P00LogDown)) + ((q11EdgeS001G004082P00LogK : Rat) * L2.hi)) = N3.frac (23907707473933022672315861994855522030562508001961739501800757020995422287919002400775224911338713779394906064691528037638112015874334306764759120695746876080492142144304413) (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1688225025187 : Int) * 15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 ≤ (23907707473920688523009532251993157611061734863397368753484369111311376831375213930976467107529531807091261278194252902258150206707538482011259671483270235913749949552478947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3305683686391551481887491374546157933308479716354170635934923001471067100413218806169567077553440082955466832573495097973464065652202326905471196197045772684009751940431872 rfl
  have hInt114 : (23907707473920688523009532251993157611061734863397368753484369111311376831375213930976467107529531807091261278194252902258150206707538482011259671483270235913749949552478947 : Int) * 1099511627776 < ((1688225025187 : Int)+1) * 15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12264990820182567978426242658742924480188504806798082325196898438613794182552157453937244500543724192301237378535046092014049750708906265357684425887562227315990248059568127 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) + ((q11EdgeS001G004082P00LogK : Rat) * L2.lo))) = N3.frac (1688225025187) 1099511627776 := root129_rdn_cert (1688225025187 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1688225025189 : Int)-1) * 15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 < (23907707473933022672315861994855522030562508001961739501800757020995422287919002400775224911338713779394906064691528037638112015874334306764759120695746876080492142144304413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1296549760852268856375577754657466393219176431712799708153995342624137267700250555079279162030903547013732111617530957683505814251707090571947492222570008261316224890175487 rfl
  have hInt118 : (23907707473933022672315861994855522030562508001961739501800757020995422287919002400775224911338713779394906064691528037638112015874334306764759120695746876080492142144304413 : Int) * 1099511627776 ≤ (1688225025189 : Int) * 15570674506574119460313734033289082413496984523152252961131821440084861282965376260106811578097164275256704211108541189987513816361108592263155622084608000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14274124745721850603938156278631616020277808091439453252977826097460724015265125705027532416066260728242972099491010232304008002109401501691208129862037991738683775109824512 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) + ((q11EdgeS001G004082P00LogUp - q11EdgeS001G004082P00LogDown) / q11EdgeS001G004082P00LogDown)) + ((q11EdgeS001G004082P00LogK : Rat) * L2.hi))) = N3.frac (1688225025189) 1099511627776 := root129_rup_cert (1688225025189 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G004082P00LogPositive.lo = N3.frac (1688225025187) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G004082P00LogPositive.hi = N3.frac (1688225025189) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1688225025187 : Int) * 1099511627776 = (1688225025187 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) + ((q11EdgeS001G004082P00LogK : Rat) * L2.lo))) = q11EdgeS001G004082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1688225025189 : Int) * 1099511627776 = (1688225025189 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G004082P00LogY * q11EdgeS001G004082P00LogP6) / ((1 : Rat) - (q11EdgeS001G004082P00LogY ^ 2))))) + ((q11EdgeS001G004082P00LogUp - q11EdgeS001G004082P00LogDown) / q11EdgeS001G004082P00LogDown)) + ((q11EdgeS001G004082P00LogK : Rat) * L2.hi))) = q11EdgeS001G004082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G004082P00LogValue : QI := ⟨((1688225025187 : Rat) / 1099511627776), ((1688225025189 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082P00LogValue_exact : logI q11EdgeS001G004082P00LogArgument = q11EdgeS001G004082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P00LogArgument q11EdgeS001G004082P00LogK q11EdgeS001G004082P00LogPositive q11EdgeS001G004082P00LogValue q11EdgeS001G004082P00LogK_exact q11EdgeS001G004082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P00LogArgument = N3.frac (454508078473160617505890917987964436070321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (454508078473160617505890917987964436070321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454508078473160617505890917987964436070320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P00LogPositive.lo = N3.frac (1688225025187) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082P00LogPositive.hi = N3.frac (1688225025189) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G004082P00LogValue.lo = N3.frac (1688225025187) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082P00LogValue.hi = N3.frac (1688225025189) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1688225025187 : Int) * 1099511627776 = (1688225025187 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082P00LogPositive.lo = q11EdgeS001G004082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1688225025189 : Int) * 1099511627776 = (1688225025189 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G004082P00LogPositive.hi = q11EdgeS001G004082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P00AtanMagnitude : Rat := ((224576399236440413037 : Rat) / 8144845862500000000)
def q11EdgeS001G004082P00AtanReduced : Rat := ((8144845862500000000 : Rat) / 224576399236440413037)
def q11EdgeS001G004082P00AtanRatio : Rat := ((8144845862500000000 : Rat) / 224576399236440413037)
def q11EdgeS001G004082P00AtanDown : Rat := ((39876642259 : Rat) / 1099511627776)
def q11EdgeS001G004082P00AtanUp : Rat := ((9969160565 : Rat) / 274877906944)
def q11EdgeS001G004082P00AtanIndex : Nat := 0
theorem q11EdgeS001G004082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P00AtanArgument = q11EdgeS001G004082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P00AtanArgument = N3.frac (224576399236440413037) (8144845862500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (0 : Int) * 8144845862500000000 ≤ (224576399236440413037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224576399236440413037 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P00AtanMagnitude = N3.frac (224576399236440413037) (8144845862500000000) := rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224576399236440413037 : Int) * 8144845862500000000 = (224576399236440413037 : Int) * 8144845862500000000 := rfl
  have hBridge11 : q11EdgeS001G004082P00AtanArgument = q11EdgeS001G004082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P00AtanMagnitude = q11EdgeS001G004082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P00AtanMagnitude = N3.frac (224576399236440413037) (8144845862500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt5 : (1 : Int) * 8144845862500000000 < (224576399236440413037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216431553373940413036 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8144845862500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8144845862500000000 * (224576399236440413037 : Int) = (8144845862500000000 : Int) * 1 * (224576399236440413037 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P00AtanMagnitude) = N3.frac (8144845862500000000) (224576399236440413037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P00AtanReduced = N3.frac (8144845862500000000) (224576399236440413037) := rfl
  have hInt14 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8144845862500000000 : Int) * 224576399236440413037 = (8144845862500000000 : Int) * 224576399236440413037 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P00AtanMagnitude) = q11EdgeS001G004082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P00AtanIndex_exact : atIdx q11EdgeS001G004082P00AtanReduced = q11EdgeS001G004082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P00AtanReduced = N3.frac (8144845862500000000) (224576399236440413037) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (224576399236440413037 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 224576399236440413036 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8144845862500000000 : Int) * 8 < (1 : Int) * 224576399236440413037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159417632336440413036 rfl
  have hBridge13 : q11EdgeS001G004082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P00AtanIndex]
theorem q11EdgeS001G004082P00AtanRatio_exact : (q11EdgeS001G004082P00AtanReduced - (q11EdgeS001G004082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P00AtanReduced * ((q11EdgeS001G004082P00AtanIndex : Rat) / 4)) = q11EdgeS001G004082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P00AtanReduced = N3.frac (8144845862500000000) (224576399236440413037) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8144845862500000000 : Int) * 1 - (0 : Int) * 224576399236440413037) * (224576399236440413037 : Int) = (8144845862500000000 : Int) * 224576399236440413037 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P00AtanReduced - ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8144845862500000000) (224576399236440413037) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8144845862500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 224576399236440413037 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P00AtanReduced * ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P00AtanReduced * ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8144845862500000000 : Int) * 1 * (224576399236440413037 : Int) = (8144845862500000000 : Int) * 224576399236440413037 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P00AtanReduced - ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P00AtanReduced * ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8144845862500000000) (224576399236440413037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P00AtanRatio = N3.frac (8144845862500000000) (224576399236440413037) := rfl
  have hInt35 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (224576399236440413037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8144845862500000000 : Int) * 224576399236440413037 = (8144845862500000000 : Int) * 224576399236440413037 := rfl
  have hBridge38 : ((q11EdgeS001G004082P00AtanReduced - ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P00AtanReduced * ((q11EdgeS001G004082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P00AtanDown_exact : rdn q11EdgeS001G004082P00AtanRatio = q11EdgeS001G004082P00AtanDown := by
  have hBridge1 : q11EdgeS001G004082P00AtanRatio = N3.frac (8144845862500000000) (224576399236440413037) := rfl
  have hInt2 : 0 < (224576399236440413037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39876642259 : Int) * 224576399236440413037 ≤ (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96098569553351269417 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 < ((39876642259 : Int)+1) * 224576399236440413037 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128477829683089143619 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P00AtanRatio) = N3.frac (39876642259) 1099511627776 := root129_rdn_cert (39876642259 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39876642259 : Int) * 1099511627776 = (39876642259 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P00AtanRatio) = q11EdgeS001G004082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P00AtanUp_exact : rup q11EdgeS001G004082P00AtanRatio = q11EdgeS001G004082P00AtanUp := by
  have hBridge1 : q11EdgeS001G004082P00AtanRatio = N3.frac (8144845862500000000) (224576399236440413037) := rfl
  have hInt2 : 0 < (224576399236440413037 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39876642260 : Int)-1) * 224576399236440413037 < (8144845862500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96098569553351269416 rfl
  have hInt4 : (8144845862500000000 : Int) * 1099511627776 ≤ (39876642260 : Int) * 224576399236440413037 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128477829683089143620 rfl
  have hBridge5 : (rup q11EdgeS001G004082P00AtanRatio) = N3.frac (39876642260) 1099511627776 := root129_rup_cert (39876642260 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P00AtanUp = N3.frac (9969160565) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39876642260 : Int) * 274877906944 = (9969160565 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P00AtanRatio) = q11EdgeS001G004082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P00AtanH0 : Rat := ((8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G004082P00AtanH1 : Rat := ((2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G004082P00AtanH2 : Rat := ((1223275810592827420062424250768723008467443504367529643229530499586404126493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G004082P00AtanH3 : Rat := ((144540798960938227391567240774283325994631852190255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G004082P00AtanH4 : Rat := ((13283872696380250540160207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P00AtanP1 : Rat := ((1590146597852264623081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082P00AtanP2 : Rat := ((2528566202661131789997834598469398997932561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082P00AtanP3 : Rat := ((4020790944605818581679920268296347575068375226130510198922040441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082P00AtanP4 : Rat := ((6393647041240135802949667681497667343269897968225153435590873092351048405952304018721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082P00AtanP5 : Rat := ((10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082P00AtanP6 : Rat := ((16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082P00AtanH6_exact : hsum (-q11EdgeS001G004082P00AtanDown ^ 2) 6 0 = q11EdgeS001G004082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge8 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (-1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P00AtanH5_exact : hsum (-q11EdgeS001G004082P00AtanDown ^ 2) 5 1 = q11EdgeS001G004082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge8 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (-1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1590146597852264623081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH6)) = q11EdgeS001G004082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P00AtanDown ^ 2) 5 0 q11EdgeS001G004082P00AtanH6 q11EdgeS001G004082P00AtanH5 q11EdgeS001G004082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0975f9797d55ad5e : q11EdgeS001G004082P00AtanH4 = N3.frac (13283872696380250540160207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanH4_exact : hsum (-q11EdgeS001G004082P00AtanDown ^ 2) 4 2 = q11EdgeS001G004082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge8 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (-1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P00AtanH4 = N3.frac (13283872696380250540160207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0975f9797d55ad5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1590146597852264623081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1590146597852264623081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH5) = N3.frac (-1590146597852264623081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1590146597852264623081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13283872696380250540160207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH5)) = N3.frac (13283872696380250540160207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13283872696380250540160207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13283872696380250540160207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH5)) = q11EdgeS001G004082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P00AtanDown ^ 2) 4 1 q11EdgeS001G004082P00AtanH5 q11EdgeS001G004082P00AtanH4 q11EdgeS001G004082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6db11d4fad938ab9 : q11EdgeS001G004082P00AtanH3 = N3.frac (144540798960938227391567240774283325994631852190255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanH3_exact : hsum (-q11EdgeS001G004082P00AtanDown ^ 2) 3 3 = q11EdgeS001G004082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge8 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (-1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P00AtanH3 = N3.frac (144540798960938227391567240774283325994631852190255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6db11d4fad938ab9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P00AtanH4 = N3.frac (13283872696380250540160207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0975f9797d55ad5e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1590146597852264623081 : Int) * (13283872696380250540160207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-21123304974451644371079666375527564472209937767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH4) = N3.frac (-21123304974451644371079666375527564472209937767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-21123304974451644371079666375527564472209937767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144540798960938227391567240774283325994631852190255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH4)) = N3.frac (144540798960938227391567240774283325994631852190255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144540798960938227391567240774283325994631852190255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144540798960938227391567240774283325994631852190255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH4)) = q11EdgeS001G004082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P00AtanDown ^ 2) 3 2 q11EdgeS001G004082P00AtanH4 q11EdgeS001G004082P00AtanH3 q11EdgeS001G004082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0a00a4316867c0f2 : q11EdgeS001G004082P00AtanH2 = N3.frac (1223275810592827420062424250768723008467443504367529643229530499586404126493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanH2_exact : hsum (-q11EdgeS001G004082P00AtanDown ^ 2) 2 4 = q11EdgeS001G004082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge8 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (-1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P00AtanH2 = N3.frac (1223275810592827420062424250768723008467443504367529643229530499586404126493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a00a4316867c0f2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P00AtanH3 = N3.frac (144540798960938227391567240774283325994631852190255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6db11d4fad938ab9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1590146597852264623081 : Int) * (144540798960938227391567240774283325994631852190255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-229841059718584067760183449223904600200567233454858949748519581876275655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH3) = N3.frac (-229841059718584067760183449223904600200567233454858949748519581876275655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-229841059718584067760183449223904600200567233454858949748519581876275655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223275810592827420062424250768723008467443504367529643229530499586404126493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH3)) = N3.frac (1223275810592827420062424250768723008467443504367529643229530499586404126493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223275810592827420062424250768723008467443504367529643229530499586404126493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223275810592827420062424250768723008467443504367529643229530499586404126493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH3)) = q11EdgeS001G004082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P00AtanDown ^ 2) 2 3 q11EdgeS001G004082P00AtanH3 q11EdgeS001G004082P00AtanH2 q11EdgeS001G004082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_aa50bf9b6d494ee7 : q11EdgeS001G004082P00AtanH1 = N3.frac (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanH1_exact : hsum (-q11EdgeS001G004082P00AtanDown ^ 2) 1 5 = q11EdgeS001G004082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge8 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (-1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P00AtanH1 = N3.frac (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa50bf9b6d494ee7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P00AtanH2 = N3.frac (1223275810592827420062424250768723008467443504367529643229530499586404126493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a00a4316867c0f2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1590146597852264623081 : Int) * (1223275810592827420062424250768723008467443504367529643229530499586404126493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1945187868449155772259554258251743187522627013074980009187516442507140644008201833578699691384933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH2) = N3.frac (-1945187868449155772259554258251743187522627013074980009187516442507140644008201833578699691384933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1945187868449155772259554258251743187522627013074980009187516442507140644008201833578699691384933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH2)) = N3.frac (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH2)) = q11EdgeS001G004082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P00AtanDown ^ 2) 1 4 q11EdgeS001G004082P00AtanH2 q11EdgeS001G004082P00AtanH1 q11EdgeS001G004082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_518c3b72298afa40 : q11EdgeS001G004082P00AtanH0 = N3.frac (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanH0_exact : hsum (-q11EdgeS001G004082P00AtanDown ^ 2) 0 6 = q11EdgeS001G004082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge8 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (-1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P00AtanH0 = N3.frac (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_518c3b72298afa40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P00AtanH1 = N3.frac (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa50bf9b6d494ee7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1590146597852264623081 : Int) * (2465119838620201989393990516367580949178601096308858969279645540592156642632631633442942510720360347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-3919901924680037798998626107455137334496887417415458030849478967553146514911281179652056641715983777614428871928453369107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH1) = N3.frac (-3919901924680037798998626107455137334496887417415458030849478967553146514911281179652056641715983777614428871928453369107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-3919901924680037798998626107455137334496887417415458030849478967553146514911281179652056641715983777614428871928453369107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH1)) = N3.frac (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P00AtanDown ^ 2)) * q11EdgeS001G004082P00AtanH1)) = q11EdgeS001G004082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P00AtanDown ^ 2) 0 5 q11EdgeS001G004082P00AtanH1 q11EdgeS001G004082P00AtanH0 q11EdgeS001G004082P00AtanH1_exact hBridge33
theorem q11EdgeS001G004082P00AtanP0_exact : (q11EdgeS001G004082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b6c5518e4e312e2f : q11EdgeS001G004082P00AtanP1 = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanP1_exact : (q11EdgeS001G004082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P00AtanP1 = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6c5518e4e312e2f
  have hBridge2 : q11EdgeS001G004082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge10 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1590146597852264623081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00AtanP0 * (q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1590146597852264623081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1590146597852264623081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P00AtanP0 * (q11EdgeS001G004082P00AtanDown ^ 2)) = q11EdgeS001G004082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00AtanDown ^ 2) 0 q11EdgeS001G004082P00AtanP0 q11EdgeS001G004082P00AtanP1 q11EdgeS001G004082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_379dbda1584cdaa5 : q11EdgeS001G004082P00AtanP2 = N3.frac (2528566202661131789997834598469398997932561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanP2_exact : (q11EdgeS001G004082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P00AtanP2 = N3.frac (2528566202661131789997834598469398997932561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_379dbda1584cdaa5
  have hBridge2 : q11EdgeS001G004082P00AtanP1 = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b6c5518e4e312e2f
  have hBridge3 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge10 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1590146597852264623081 : Int) * (1590146597852264623081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2528566202661131789997834598469398997932561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00AtanP1 * (q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (2528566202661131789997834598469398997932561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2528566202661131789997834598469398997932561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2528566202661131789997834598469398997932561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P00AtanP1 * (q11EdgeS001G004082P00AtanDown ^ 2)) = q11EdgeS001G004082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00AtanDown ^ 2) 1 q11EdgeS001G004082P00AtanP1 q11EdgeS001G004082P00AtanP2 q11EdgeS001G004082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_656829649859a377 : q11EdgeS001G004082P00AtanP3 = N3.frac (4020790944605818581679920268296347575068375226130510198922040441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanP3_exact : (q11EdgeS001G004082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P00AtanP3 = N3.frac (4020790944605818581679920268296347575068375226130510198922040441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_656829649859a377
  have hBridge2 : q11EdgeS001G004082P00AtanP2 = N3.frac (2528566202661131789997834598469398997932561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_379dbda1584cdaa5
  have hBridge3 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge10 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2528566202661131789997834598469398997932561 : Int) * (1590146597852264623081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4020790944605818581679920268296347575068375226130510198922040441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00AtanP2 * (q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (4020790944605818581679920268296347575068375226130510198922040441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4020790944605818581679920268296347575068375226130510198922040441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4020790944605818581679920268296347575068375226130510198922040441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P00AtanP2 * (q11EdgeS001G004082P00AtanDown ^ 2)) = q11EdgeS001G004082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00AtanDown ^ 2) 2 q11EdgeS001G004082P00AtanP2 q11EdgeS001G004082P00AtanP3 q11EdgeS001G004082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58ed79c5e49f32c5 : q11EdgeS001G004082P00AtanP4 = N3.frac (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanP4_exact : (q11EdgeS001G004082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P00AtanP4 = N3.frac (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58ed79c5e49f32c5
  have hBridge2 : q11EdgeS001G004082P00AtanP3 = N3.frac (4020790944605818581679920268296347575068375226130510198922040441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_656829649859a377
  have hBridge3 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge10 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4020790944605818581679920268296347575068375226130510198922040441 : Int) * (1590146597852264623081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00AtanP3 * (q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P00AtanP3 * (q11EdgeS001G004082P00AtanDown ^ 2)) = q11EdgeS001G004082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00AtanDown ^ 2) 3 q11EdgeS001G004082P00AtanP3 q11EdgeS001G004082P00AtanP4 q11EdgeS001G004082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_84f155e9aabe61bd : q11EdgeS001G004082P00AtanP5 = N3.frac (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanP5_exact : (q11EdgeS001G004082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P00AtanP5 = N3.frac (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84f155e9aabe61bd
  have hBridge2 : q11EdgeS001G004082P00AtanP4 = N3.frac (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58ed79c5e49f32c5
  have hBridge3 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge10 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6393647041240135802949667681497667343269897968225153435590873092351048405952304018721 : Int) * (1590146597852264623081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00AtanP4 * (q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P00AtanP4 * (q11EdgeS001G004082P00AtanDown ^ 2)) = q11EdgeS001G004082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00AtanDown ^ 2) 4 q11EdgeS001G004082P00AtanP4 q11EdgeS001G004082P00AtanP5 q11EdgeS001G004082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_45d48ae73d8c2ae7 : q11EdgeS001G004082P00AtanP6 = N3.frac (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanP6_exact : (q11EdgeS001G004082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P00AtanP6 = N3.frac (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_45d48ae73d8c2ae7
  have hBridge2 : q11EdgeS001G004082P00AtanP5 = N3.frac (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_84f155e9aabe61bd
  have hBridge3 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39876642259 : Int) * (39876642259 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1590146597852264623081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P00AtanDown ^ 2) = (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanDown) := pow_two q11EdgeS001G004082P00AtanDown
  have hBridge10 : (q11EdgeS001G004082P00AtanDown ^ 2) = N3.frac (1590146597852264623081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10166836090496199792593751828924547403924475722603084099350423639388134018683601953512748703815774632699401 : Int) * (1590146597852264623081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P00AtanP5 * (q11EdgeS001G004082P00AtanDown ^ 2)) = N3.frac (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P00AtanP5 * (q11EdgeS001G004082P00AtanDown ^ 2)) = q11EdgeS001G004082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P00AtanDown ^ 2) 5 q11EdgeS001G004082P00AtanP5 q11EdgeS001G004082P00AtanP6 q11EdgeS001G004082P00AtanP5_exact hBridge19
def q11EdgeS001G004082P00AtanSeries : QI := ⟨((5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Rat) / (45045 * 2 ^ 520)), ((5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082P00AtanShifted : QI := ⟨((5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Rat) / (45045 * 2 ^ 520)), ((5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082P00AtanPositive : QI := ⟨((4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G004082P00AtanValue : QI := ⟨((1687249653893 : Rat) / 1099511627776), ((1687249653895 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_843e2d38ac17a007 : q11EdgeS001G004082P00AtanSeries.lo = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_53e2524023170bc5 : q11EdgeS001G004082P00AtanSeries.hi = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanSeries_exact : atser q11EdgeS001G004082P00AtanRatio = q11EdgeS001G004082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P00AtanRatio q11EdgeS001G004082P00AtanDown q11EdgeS001G004082P00AtanUp q11EdgeS001G004082P00AtanH0 q11EdgeS001G004082P00AtanP6 q11EdgeS001G004082P00AtanSeries
    q11EdgeS001G004082P00AtanDown_exact q11EdgeS001G004082P00AtanUp_exact q11EdgeS001G004082P00AtanH0_exact q11EdgeS001G004082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P00AtanDown = N3.frac (39876642259) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P00AtanUp = N3.frac (9969160565) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G004082P00AtanH0 = N3.frac (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_518c3b72298afa40
  have hBridge7 : q11EdgeS001G004082P00AtanP6 = N3.frac (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_45d48ae73d8c2ae7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39876642259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39876642259 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (39876642259 : Int) * (8943575925646458225358761304882981007217933684735844013927385191445790863773443458212069092473961602147790062013641611178733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (356639777703208597963019326486190663482321038395396940657808952882578029266024207607686494956774956081349910350353411706810711149877847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanH0) = N3.frac (356639777703208597963019326486190663482321038395396940657808952882578029266024207607686494956774956081349910350353411706810711149877847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39876642259 : Int) * (16166759820224150870218111596724679501949723302100620524201738642782429631950464370978143378194793005091699897887993210839474481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (644676097838253617443731173445129320615679409121902627865505783404051138804129704130420885400283501880597282318266334920066484954396692579 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanP6) = N3.frac (644676097838253617443731173445129320615679409121902627865505783404051138804129704130420885400283501880597282318266334920066484954396692579) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (644676097838253617443731173445129320615679409121902627865505783404051138804129704130420885400283501880597282318266334920066484954396692579 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (644676097838253617443731173445129320615679409121902627865505783404051138804129704130420885400283501880597282318266334920066484954396692579 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanP6) / (13 : Rat)) = N3.frac (644676097838253617443731173445129320615679409121902627865505783404051138804129704130420885400283501880597282318266334920066484954396692579) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((356639777703208597963019326486190663482321038395396940657808952882578029266024207607686494956774956081349910350353411706810711149877847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (644676097838253617443731173445129320615679409121902627865505783404051138804129704130420885400283501880597282318266334920066484954396692579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanH0) - ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanP6) / (13 : Rat))) = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((356639777703208597963019326486190663482321038395396940657808952882578029266024207607686494956774956081349910350353411706810711149877847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (644676097838253617443731173445129320615679409121902627865505783404051138804129704130420885400283501880597282318266334920066484954396692579 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5604963462371397873180029203692098423741165845151207674318194717456803841995728959201078937848920463354706868754295298109670422726825643285962416140283254066171 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanH0) + ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanP6) / (13 : Rat))) = N3.frac (5604963462371397873180029203692098423741165845151207674318194717456803841995728959201078937848920463354706868754295298109670422726825643285962416140283254066171) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9969160565 : Int) * 1099511627776 - (39876642259 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G004082P00AtanUp - q11EdgeS001G004082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((5604963462371397873180029203692098423741165845151207674318194717456803841995728959201078937848920463354706868754295298109670422726825643285962416140283254066171 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanH0) + ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P00AtanUp - q11EdgeS001G004082P00AtanDown)) = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P00AtanSeries.lo = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_843e2d38ac17a007
  have hBridge52 : q11EdgeS001G004082P00AtanSeries.hi = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53e2524023170bc5
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanH0) - ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanP6) / (13 : Rat))) = q11EdgeS001G004082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanH0) + ((q11EdgeS001G004082P00AtanDown * q11EdgeS001G004082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P00AtanUp - q11EdgeS001G004082P00AtanDown)) = q11EdgeS001G004082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_82475019cd3b22cd : q11EdgeS001G004082P00AtanShifted.lo = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f416f928f545fa11 : q11EdgeS001G004082P00AtanShifted.hi = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanShifted_exact : atanS q11EdgeS001G004082P00AtanReduced = q11EdgeS001G004082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P00AtanReduced q11EdgeS001G004082P00AtanRatio q11EdgeS001G004082P00AtanIndex q11EdgeS001G004082P00AtanSeries q11EdgeS001G004082P00AtanShifted
    q11EdgeS001G004082P00AtanIndex_exact q11EdgeS001G004082P00AtanRatio_exact q11EdgeS001G004082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P00AtanSeries.lo = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_843e2d38ac17a007
  have hBridge5 : q11EdgeS001G004082P00AtanSeries.hi = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53e2524023170bc5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P00AtanSeries.lo) = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P00AtanSeries.hi) = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P00AtanShifted.lo = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82475019cd3b22cd
  have hBridge17 : q11EdgeS001G004082P00AtanShifted.hi = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f416f928f545fa11
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P00AtanSeries.lo) = q11EdgeS001G004082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P00AtanSeries.hi) = q11EdgeS001G004082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_cd8c5cf5ab6f3097 : q11EdgeS001G004082P00AtanPositive.lo = N3.frac (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_536a309cf8e80c67 : q11EdgeS001G004082P00AtanPositive.hi = N3.frac (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P00AtanPositive_exact : atanP q11EdgeS001G004082P00AtanMagnitude = q11EdgeS001G004082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P00AtanMagnitude q11EdgeS001G004082P00AtanReduced q11EdgeS001G004082P00AtanShifted q11EdgeS001G004082P00AtanPositive
    q11EdgeS001G004082P00AtanReduced_exact q11EdgeS001G004082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P00AtanMagnitude = N3.frac (224576399236440413037) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (1 : Int) * 8144845862500000000 < (224576399236440413037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216431553373940413036 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P00AtanShifted.lo = N3.frac (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82475019cd3b22cd
  have hBridge24 : q11EdgeS001G004082P00AtanShifted.hi = N3.frac (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f416f928f545fa11
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5604963462512017036629013073754682470957199021393653277654538342947254567242053829176215280207239651767201864595189702222034184055151097350435956951905095044091 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P00AtanShifted.hi) = N3.frac (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (5604963462371397868712423845673000854856108813176461482451536412242018630887773880211004545936301613730890132930330630077131256261239942289901675406314174493701 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P00AtanShifted.lo) = N3.frac (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P00AtanPositive.lo = N3.frac (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd8c5cf5ab6f3097
  have hBridge46 : q11EdgeS001G004082P00AtanPositive.hi = N3.frac (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536a309cf8e80c67
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P00AtanShifted.hi) = q11EdgeS001G004082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P00AtanShifted.lo) = q11EdgeS001G004082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P00AtanValue_exact : atanI q11EdgeS001G004082P00AtanArgument = q11EdgeS001G004082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P00AtanArgument q11EdgeS001G004082P00AtanMagnitude q11EdgeS001G004082P00AtanPositive q11EdgeS001G004082P00AtanValue
    q11EdgeS001G004082P00AtanMagnitude_exact q11EdgeS001G004082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P00AtanArgument = N3.frac (224576399236440413037) (8144845862500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8144845862500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8144845862499999999 rfl
  have hInt7 : (0 : Int) * 8144845862500000000 ≤ (224576399236440413037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224576399236440413037 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P00AtanPositive.lo = N3.frac (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd8c5cf5ab6f3097
  have hBridge10 : q11EdgeS001G004082P00AtanPositive.hi = N3.frac (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_536a309cf8e80c67
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1687249653893 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1860012892114901398371460444132074669910770719980110864206967815740110135539680332868344481089882868601610361911443072196804140762817922136993937287281260480112748749737951232 rfl
  have hInt13 : (4525368401720236268077933167373107873015883834869788836402566033683460378330645053323383343161512968882708254439927260609073084149244104755126123258792425950200985563860843057 : Int) * 1099511627776 < ((1687249653893 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1088984706538732812323422153739909406321202099300086204638529377777696801641290973625993545086524186575623451819075795775399685659370228464749733217987577919887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P00AtanPositive.lo) = N3.frac (1687249653893) 1099511627776 := root129_rdn_cert (1687249653893 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1687249653895 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1860013002019662266191987977052482483407004204258413380697726945236695015145623150059442627834443036712582969674653846072119878581718975211820427282238400185878453218101428223 rfl
  have hInt17 : (4525368401722918365869407533648573645694821546813486674020111280064125659946278330553889147528794054473184547607019529042019932230079147578655169916721064620201700681523905999 : Int) * 1099511627776 ≤ (1687249653895 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1088984596633971944502894620819501592824968615021783688147770248281111922035348156434895398341964018464650844055865021900083947840469175389923243223030438214121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G004082P00AtanPositive.hi) = N3.frac (1687249653895) 1099511627776 := root129_rup_cert (1687249653895 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P00AtanValue.lo = N3.frac (1687249653893) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G004082P00AtanValue.hi = N3.frac (1687249653895) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687249653893 : Int) * 1099511627776 = (1687249653893 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P00AtanPositive.lo) = q11EdgeS001G004082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687249653895 : Int) * 1099511627776 = (1687249653895 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P00AtanPositive.hi) = q11EdgeS001G004082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P00 : EV := ⟨⟨((-418208999957 : Rat) / 1099511627776), ((-418208999953 : Rat) / 1099511627776)⟩, ⟨((1688225025187 : Rat) / 2199023255552), ((1688225025189 : Rat) / 2199023255552)⟩, ⟨((1687249653893 : Rat) / 1099511627776), ((1687249653895 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G004082P00AtU_exact : edge q11EdgeS001G004082P00U q11EdgeS001G004082Y = q11EdgeS001G004082P00 := by
  refine q11Edge082_exact q11EdgeS001G004082P00U q11EdgeS001G004082Y q11EdgeS001G004082P00LogArgument q11EdgeS001G004082P00AtanArgument q11EdgeS001G004082P00LogValue q11EdgeS001G004082P00AtanValue q11EdgeS001G004082P00
    q11EdgeS001G004082P00LogArgument_exact q11EdgeS001G004082P00AtanArgument_exact q11EdgeS001G004082P00LogValue_exact q11EdgeS001G004082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P00U = N3.frac (673729197709321239111) (312864323564914445000) := rfl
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
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (673729197709321239111 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673729197709321239111 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P00LogValue.lo = N3.frac (1688225025187) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082P00LogValue.hi = N3.frac (1688225025189) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1688225025187 : Int) * (2199023255552 : Int) = (1688225025187 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.lo) = N3.frac (1688225025187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1688225025189 : Int) * (2199023255552 : Int) = (1688225025189 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.hi) = N3.frac (1688225025189) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P00AtanValue.lo = N3.frac (1687249653893) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G004082P00AtanValue.hi = N3.frac (1687249653895) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1688225025187 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510798230365 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.lo) - (1 : Rat)) = N3.frac (-510798230365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137599184670358494649650249728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (673729197709321239111 : Int) * (-510798230365 : Int) * (137599184670358494649650249728000 : Int) = (-68827936387030500120641565161103 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.lo) - (1 : Rat))) = N3.frac (-68827936387030500120641565161103) (137599184670358494649650249728000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (1687249653893 : Int) * (2149987260474351478900785152 : Int) = (257669781797155463769609375 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.lo) = N3.frac (257669781797155463769609375) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137599184670358494649650249728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137599184670358494649650249728000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-68827936387030500120641565161103 : Int) * 2149987260474351478900785152 + (257669781797155463769609375 : Int) * 137599184670358494649650249728000) * (137599184670358494649650249728000 : Int) = (-52337070352012550439386565161103 : Int) * 137599184670358494649650249728000 * 2149987260474351478900785152 := rfl
  have hBridge57 : ((q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.lo)) = N3.frac (-52337070352012550439386565161103) (137599184670358494649650249728000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1688225025189 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-510798230363 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.hi) - (1 : Rat)) = N3.frac (-510798230363) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (673729197709321239111 : Int) * (-510798230363 : Int) * (687995923351792473248251248640000 : Int) = (-344139681933805042207789183327293 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.hi) - (1 : Rat))) = N3.frac (-344139681933805042207789183327293) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (1687249653895 : Int) * (2149987260474351478900785152 : Int) = (257669781797460895489453125 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.hi) = N3.frac (257669781797460895489453125) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-344139681933805042207789183327293 : Int) * 2149987260474351478900785152 + (257669781797460895489453125 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-261685351758617555651164183327293 : Int) * 687995923351792473248251248640000 * 2149987260474351478900785152 := rfl
  have hBridge77 : ((q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.hi)) = N3.frac (-261685351758617555651164183327293) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137599184670358494649650249728000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-418208999957 : Int) * 137599184670358494649650249728000 ≤ (-52337070352012550439386565161103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120842096918939735372340052099072 rfl
  have hInt80 : (-52337070352012550439386565161103 : Int) * 1099511627776 < ((-418208999957 : Int)+1) * 137599184670358494649650249728000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16757087751418759277310197628927 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.lo))) = N3.frac (-418208999957) 1099511627776 := root129_rdn_cert (-418208999957 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-418208999953 : Int)-1) * 687995923351792473248251248640000 < (-261685351758617555651164183327293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129233121033653833444596364869631 rfl
  have hInt84 : (-261685351758617555651164183327293 : Int) * 1099511627776 ≤ (-418208999953 : Int) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 558762802318138639803654883770368 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.hi))) = N3.frac (-418208999953) 1099511627776 := root129_rup_cert (-418208999953 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P00.g.lo = N3.frac (-418208999957) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-418208999957 : Int) * 1099511627776 = (-418208999957 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.lo))) = q11EdgeS001G004082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P00.g.hi = N3.frac (-418208999953) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-418208999953 : Int) * 1099511627776 = (-418208999953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P00AtanValue.hi))) = q11EdgeS001G004082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P00.l.lo = N3.frac (1688225025187) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1688225025187 : Int) * 2199023255552 = (1688225025187 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.lo) = q11EdgeS001G004082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P00.l.hi = N3.frac (1688225025189) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1688225025189 : Int) * 2199023255552 = (1688225025189 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P00LogValue.hi) = q11EdgeS001G004082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P00.a.lo = N3.frac (1687249653893) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687249653893 : Int) * 1099511627776 = (1687249653893 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G004082P00AtanValue.lo = q11EdgeS001G004082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P00.a.hi = N3.frac (1687249653895) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687249653895 : Int) * 1099511627776 = (1687249653895 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G004082P00AtanValue.hi = q11EdgeS001G004082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P00_exact : edge (q11EdgeS001G004082X - pinnedEdge 0) q11EdgeS001G004082Y = q11EdgeS001G004082P00 := by
  rw [q11EdgeS001G004082P00U_exact]
  exact q11EdgeS001G004082P00AtU_exact

end Li2Lean.P0.Q11Data
end
