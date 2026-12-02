/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G020.Coordinates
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
def q11EdgeS000G020082F03U : Rat := ((29536141408216642205949 : Rat) / 5001236315068554005000)
def q11EdgeS000G020082F03LogArgument : Rat := ((872416066085424792411850879517782448930990601 : Rat) / 25012364679160488783694082801601540025000000)
def q11EdgeS000G020082F03AtanArgument : Rat := ((9845380469405547401983 : Rat) / 60015552850000000000)
theorem q11EdgeS000G020082F03U_exact : q11EdgeS000G020082X + frequencyEdge 3 = q11EdgeS000G020082F03U := by
  have hBridge1 : q11EdgeS000G020082X = N3.frac (12031814305476703188449) (5001236315068554005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031814305476703188449 : Int) * 2 + (7 : Int) * 5001236315068554005000) * (5001236315068554005000 : Int) = (29536141408216642205949 : Int) * 5001236315068554005000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G020082X + frequencyEdge 3) = N3.frac (29536141408216642205949) (5001236315068554005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G020082F03U = N3.frac (29536141408216642205949) (5001236315068554005000) := rfl
  have hInt9 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29536141408216642205949 : Int) * 5001236315068554005000 = (29536141408216642205949 : Int) * 5001236315068554005000 := rfl
  have hBridge12 : (q11EdgeS000G020082X + frequencyEdge 3) = q11EdgeS000G020082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G020082F03LogArgument_exact : q11EdgeS000G020082F03U ^ 2 + q11EdgeS000G020082Y ^ 2 = q11EdgeS000G020082F03LogArgument := by
  have hBridge1 : q11EdgeS000G020082F03U = N3.frac (29536141408216642205949) (5001236315068554005000) := rfl
  have hInt2 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29536141408216642205949 : Int) * (29536141408216642205949 : Int) * (25012364679160488783694082801601540025000000 : Int) = (872383649286169772123748379517782448930990601 : Int) * 5001236315068554005000 * 5001236315068554005000 := rfl
  have hBridge6 : (q11EdgeS000G020082F03U * q11EdgeS000G020082F03U) = N3.frac (872383649286169772123748379517782448930990601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03U ^ 2) = (q11EdgeS000G020082F03U * q11EdgeS000G020082F03U) := pow_two q11EdgeS000G020082F03U
  have hBridge8 : (q11EdgeS000G020082F03U ^ 2) = N3.frac (872383649286169772123748379517782448930990601) (25012364679160488783694082801601540025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt10 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36009331710000000 : Int) * (36009331710000000 : Int) * (1000494587166419551347763312064061601 : Int) = (1296671970200811524100000000000000 : Int) * 1000247263013710801 * 1000247263013710801 := rfl
  have hBridge14 : (q11EdgeS000G020082Y * q11EdgeS000G020082Y) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G020082Y ^ 2) = (q11EdgeS000G020082Y * q11EdgeS000G020082Y) := pow_two q11EdgeS000G020082Y
  have hBridge16 : (q11EdgeS000G020082Y ^ 2) = N3.frac (1296671970200811524100000000000000) (1000494587166419551347763312064061601) := hBridge15.trans hBridge14
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000494587166419551347763312064061601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((872383649286169772123748379517782448930990601 : Int) * 1000494587166419551347763312064061601 + (1296671970200811524100000000000000 : Int) * 25012364679160488783694082801601540025000000) * (25012364679160488783694082801601540025000000 : Int) = (872416066085424792411850879517782448930990601 : Int) * 25012364679160488783694082801601540025000000 * 1000494587166419551347763312064061601 := rfl
  have hBridge21 : ((q11EdgeS000G020082F03U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = N3.frac (872416066085424792411850879517782448930990601) (25012364679160488783694082801601540025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G020082F03LogArgument = N3.frac (872416066085424792411850879517782448930990601) (25012364679160488783694082801601540025000000) := rfl
  have hInt23 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (872416066085424792411850879517782448930990601 : Int) * 25012364679160488783694082801601540025000000 = (872416066085424792411850879517782448930990601 : Int) * 25012364679160488783694082801601540025000000 := rfl
  have hBridge26 : ((q11EdgeS000G020082F03U ^ 2) + (q11EdgeS000G020082Y ^ 2)) = q11EdgeS000G020082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G020082F03AtanArgument_exact : q11EdgeS000G020082F03U / q11EdgeS000G020082Y = q11EdgeS000G020082F03AtanArgument := by
  have hBridge1 : q11EdgeS000G020082F03U = N3.frac (29536141408216642205949) (5001236315068554005000) := rfl
  have hBridge2 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
  have hInt3 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36009331710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29536141408216642205949 : Int) * 1000247263013710801 * (60015552850000000000 : Int) = (9845380469405547401983 : Int) * 5001236315068554005000 * (36009331710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G020082F03U / q11EdgeS000G020082Y) = N3.frac (9845380469405547401983) (60015552850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G020082F03AtanArgument = N3.frac (9845380469405547401983) (60015552850000000000) := rfl
  have hInt10 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9845380469405547401983 : Int) * 60015552850000000000 = (9845380469405547401983 : Int) * 60015552850000000000 := rfl
  have hBridge13 : (q11EdgeS000G020082F03U / q11EdgeS000G020082Y) = q11EdgeS000G020082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G020082F03LogK : Int := 5
def q11EdgeS000G020082F03LogDown : Rat := ((599223387377 : Rat) / 549755813888)
def q11EdgeS000G020082F03LogUp : Rat := ((1198446774755 : Rat) / 1099511627776)
def q11EdgeS000G020082F03LogY : Rat := ((49467573489 : Rat) / 1148979201265)
theorem q11EdgeS000G020082F03LogK_exact : logRed q11EdgeS000G020082F03LogArgument = q11EdgeS000G020082F03LogK := by
  have hBridge1 : q11EdgeS000G020082F03LogArgument = N3.frac (872416066085424792411850879517782448930990601) (25012364679160488783694082801601540025000000) := rfl
  have hInt2 : (25012364679160488783694082801601540025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9444423560087737426479735782734508391369401 : Int) * 872416066085424792411850879517782448930990601 + (-329415749147505018656142941944606808476617194 : Int) * 25012364679160488783694082801601540025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G020082F03LogArgument.num = (872416066085424792411850879517782448930990601 : Int) ∧ q11EdgeS000G020082F03LogArgument.den = (25012364679160488783694082801601540025000000 : Nat) := N3.canonical hInt2 (9444423560087737426479735782734508391369401) (-329415749147505018656142941944606808476617194) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 872416066085424792411850879517782448930990601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (872416066085424792411850879517782448930990601 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 872416066085424792411850879517782448930990601 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25012364679160488783694082801601540025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25012364679160488783694082801601540025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25012364679160488783694082801601540025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (800395669733135641078210649651249280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (872416066085424792411850879517782448930990601 : Int) * 1 * (800395669733135641078210649651249280800000000 : Int) = (872416066085424792411850879517782448930990601 : Int) * 25012364679160488783694082801601540025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G020082F03LogArgument / pow2z (5 : Int)) = N3.frac (872416066085424792411850879517782448930990601) (800395669733135641078210649651249280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (800395669733135641078210649651249280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800395669733135641078210649651249280799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (872416066085424792411850879517782448930990601 : Int) * 3 ≤ (4 : Int) * 800395669733135641078210649651249280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584334480676268187077289960051649776407028197 rfl
  have hBridge42 : (q11EdgeS000G020082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (800395669733135641078210649651249280800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800395669733135641078210649651249280799999999 rfl
  have hInt45 : (2 : Int) * 800395669733135641078210649651249280800000000 ≤ (872416066085424792411850879517782448930990601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016456858790003095079131339250848785192971803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G020082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G020082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G020082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 872416066085424792411850879517782448930990601 : Int) - (Nat.log2 25012364679160488783694082801601540025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G020082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS000G020082F03LogDown_exact : rdn (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK) = q11EdgeS000G020082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogArgument = N3.frac (872416066085424792411850879517782448930990601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800395669733135641078210649651249280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872416066085424792411850879517782448930990601 : Int) * 1 * (800395669733135641078210649651249280800000000 : Int) = (872416066085424792411850879517782448930990601 : Int) * 25012364679160488783694082801601540025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK) = N3.frac (872416066085424792411850879517782448930990601) (800395669733135641078210649651249280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800395669733135641078210649651249280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1198446774754 : Int) * 800395669733135641078210649651249280800000000 ≤ (872416066085424792411850879517782448930990601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 775616839793345391619482880334969874466533376 rfl
  have hInt18 : (872416066085424792411850879517782448930990601 : Int) * 1099511627776 < ((1198446774754 : Int)+1) * 800395669733135641078210649651249280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24778829939790249458727769316279406333466623 rfl
  have hBridge19 : (rdn (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK)) = N3.frac (1198446774754) 1099511627776 := root129_rdn_cert (1198446774754 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F03LogDown = N3.frac (599223387377) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198446774754 : Int) * 549755813888 = (599223387377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK)) = q11EdgeS000G020082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F03LogUp_exact : rup (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK) = q11EdgeS000G020082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G020082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS000G020082F03LogK]
  have hBridge8 : pow2z q11EdgeS000G020082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogArgument = N3.frac (872416066085424792411850879517782448930990601) (25012364679160488783694082801601540025000000) := rfl
  have hInt10 : (25012364679160488783694082801601540025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800395669733135641078210649651249280800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (872416066085424792411850879517782448930990601 : Int) * 1 * (800395669733135641078210649651249280800000000 : Int) = (872416066085424792411850879517782448930990601 : Int) * 25012364679160488783694082801601540025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK) = N3.frac (872416066085424792411850879517782448930990601) (800395669733135641078210649651249280800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (800395669733135641078210649651249280800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1198446774755 : Int)-1) * 800395669733135641078210649651249280800000000 < (872416066085424792411850879517782448930990601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775616839793345391619482880334969874466533375 rfl
  have hInt18 : (872416066085424792411850879517782448930990601 : Int) * 1099511627776 ≤ (1198446774755 : Int) * 800395669733135641078210649651249280800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24778829939790249458727769316279406333466624 rfl
  have hBridge19 : (rup (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK)) = N3.frac (1198446774755) 1099511627776 := root129_rup_cert (1198446774755 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G020082F03LogUp = N3.frac (1198446774755) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1198446774755 : Int) * 1099511627776 = (1198446774755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G020082F03LogArgument / pow2z q11EdgeS000G020082F03LogK)) = q11EdgeS000G020082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G020082F03LogY_exact : logCoordinate q11EdgeS000G020082F03LogDown = q11EdgeS000G020082F03LogY := by
  have hBridge1 : q11EdgeS000G020082F03LogDown = N3.frac (599223387377) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((599223387377 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (49467573489 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G020082F03LogDown - (1 : Rat)) = N3.frac (49467573489) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((599223387377 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1148979201265 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G020082F03LogDown + (1 : Rat)) = N3.frac (1148979201265) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (49467573489 : Int) * 549755813888 * (1148979201265 : Int) = (49467573489 : Int) * 549755813888 * (1148979201265 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G020082F03LogDown - (1 : Rat)) / (q11EdgeS000G020082F03LogDown + (1 : Rat))) = N3.frac (49467573489) (1148979201265) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G020082F03LogDown = ((q11EdgeS000G020082F03LogDown - (1 : Rat)) / (q11EdgeS000G020082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G020082F03LogDown = N3.frac (49467573489) (1148979201265) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt23 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49467573489 : Int) * 1148979201265 = (49467573489 : Int) * 1148979201265 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G020082F03LogDown = q11EdgeS000G020082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G020082F03LogH0 : Rat := ((44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876 : Rat) / 44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875)
def q11EdgeS000G020082F03LogH1 : Rat := ((33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843 : Rat) / 100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625)
def q11EdgeS000G020082F03LogH2 : Rat := ((5068403006213712614244113643795507168860968201971748936594009948674274336 : Rat) / 25308458183929736108662685731707102864831790475394850383673611953125296875)
def q11EdgeS000G020082F03LogH3 : Rat := ((2742647100128721258681611555159407877082301217041 : Rat) / 19170849329634034798087495750992929608379120556875)
def q11EdgeS000G020082F03LogH4 : Rat := ((14543708621777137694300564 : Rat) / 130695167289016180382422275)
def q11EdgeS000G020082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F03LogP1 : Rat := ((2447040826889615633121 : Rat) / 1320153204939557377600225)
def q11EdgeS000G020082F03LogP2 : Rat := ((5988008808464613824181265570585277672200641 : Rat) / 1742804484512184981644317795544811782579920050625)
def q11EdgeS000G020082F03LogP3 : Rat := ((14652902026087550651371915126694144728464474901245824344557030561 : Rat) / 2300768925811794191696607793791554805893799134126804580333964723011390625)
def q11EdgeS000G020082F03LogP4 : Rat := ((35856249490249804207247829256123916788377542864337378902584362644037340978815760810881 : Rat) / 3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625)
def q11EdgeS000G020082F03LogP5 : Rat := ((87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601 : Rat) / 4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625)
def q11EdgeS000G020082F03LogP6 : Rat := ((214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721 : Rat) / 5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625)
theorem q11EdgeS000G020082F03LogH6_exact : hsum (q11EdgeS000G020082F03LogY ^ 2) 6 0 = q11EdgeS000G020082F03LogH6 := by
  have hBridge1 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt2 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge6 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge8 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G020082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G020082F03LogH5_exact : hsum (q11EdgeS000G020082F03LogY ^ 2) 5 1 = q11EdgeS000G020082F03LogH5 := by
  have hBridge1 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt2 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge6 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge8 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447040826889615633121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1320153204939557377600225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH6)) = q11EdgeS000G020082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 5 0 q11EdgeS000G020082F03LogH6 q11EdgeS000G020082F03LogH5 q11EdgeS000G020082F03LogH6_exact hBridge32
theorem q11EdgeS000G020082F03LogH4_exact : hsum (q11EdgeS000G020082F03LogY ^ 2) 4 2 = q11EdgeS000G020082F03LogH4 := by
  have hBridge1 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt2 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge6 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge8 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogH4 = N3.frac (14543708621777137694300564) (130695167289016180382422275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14521685254335131153602475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447040826889615633121 : Int) * (1 : Int) * (14521685254335131153602475 : Int) = (2447040826889615633121 : Int) * 1320153204939557377600225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH5) = N3.frac (2447040826889615633121) (14521685254335131153602475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14521685254335131153602475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130695167289016180382422275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14521685254335131153602475 + (2447040826889615633121 : Int) * 9) * (130695167289016180382422275 : Int) = (14543708621777137694300564 : Int) * 9 * 14521685254335131153602475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH5)) = N3.frac (14543708621777137694300564) (130695167289016180382422275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130695167289016180382422275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130695167289016180382422275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14543708621777137694300564 : Int) * 130695167289016180382422275 = (14543708621777137694300564 : Int) * 130695167289016180382422275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH5)) = q11EdgeS000G020082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 4 1 q11EdgeS000G020082F03LogH5 q11EdgeS000G020082F03LogH4 q11EdgeS000G020082F03LogH5_exact hBridge32
theorem q11EdgeS000G020082F03LogH3_exact : hsum (q11EdgeS000G020082F03LogY ^ 2) 3 3 = q11EdgeS000G020082F03LogH3 := by
  have hBridge1 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt2 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge6 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge8 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogH3 = N3.frac (2742647100128721258681611555159407877082301217041) (19170849329634034798087495750992929608379120556875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F03LogH4 = N3.frac (14543708621777137694300564) (130695167289016180382422275) := rfl
  have hInt19 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130695167289016180382422275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19170849329634034798087495750992929608379120556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447040826889615633121 : Int) * (14543708621777137694300564 : Int) * (19170849329634034798087495750992929608379120556875 : Int) = (3954338752430573240540733588989361599569708916 : Int) * 1320153204939557377600225 * 130695167289016180382422275 := rfl
  have hBridge23 : ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH4) = N3.frac (3954338752430573240540733588989361599569708916) (19170849329634034798087495750992929608379120556875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19170849329634034798087495750992929608379120556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19170849329634034798087495750992929608379120556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19170849329634034798087495750992929608379120556875 + (3954338752430573240540733588989361599569708916 : Int) * 7) * (19170849329634034798087495750992929608379120556875 : Int) = (2742647100128721258681611555159407877082301217041 : Int) * 7 * 19170849329634034798087495750992929608379120556875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH4)) = N3.frac (2742647100128721258681611555159407877082301217041) (19170849329634034798087495750992929608379120556875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19170849329634034798087495750992929608379120556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19170849329634034798087495750992929608379120556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2742647100128721258681611555159407877082301217041 : Int) * 19170849329634034798087495750992929608379120556875 = (2742647100128721258681611555159407877082301217041 : Int) * 19170849329634034798087495750992929608379120556875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH4)) = q11EdgeS000G020082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 3 2 q11EdgeS000G020082F03LogH4 q11EdgeS000G020082F03LogH3 q11EdgeS000G020082F03LogH4_exact hBridge32
theorem q11EdgeS000G020082F03LogH2_exact : hsum (q11EdgeS000G020082F03LogY ^ 2) 2 4 = q11EdgeS000G020082F03LogH2 := by
  have hBridge1 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt2 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge6 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge8 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogH2 = N3.frac (5068403006213712614244113643795507168860968201971748936594009948674274336) (25308458183929736108662685731707102864831790475394850383673611953125296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F03LogH3 = N3.frac (2742647100128721258681611555159407877082301217041) (19170849329634034798087495750992929608379120556875) := rfl
  have hInt19 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19170849329634034798087495750992929608379120556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447040826889615633121 : Int) * (2742647100128721258681611555159407877082301217041 : Int) * (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) = (6711369427765392511576497454086595894610106892778859859287558049214961 : Int) * 1320153204939557377600225 * 19170849329634034798087495750992929608379120556875 := rfl
  have hBridge23 : ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH3) = N3.frac (6711369427765392511576497454086595894610106892778859859287558049214961) (25308458183929736108662685731707102864831790475394850383673611953125296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 25308458183929736108662685731707102864831790475394850383673611953125296875 + (6711369427765392511576497454086595894610106892778859859287558049214961 : Int) * 5) * (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) = (5068403006213712614244113643795507168860968201971748936594009948674274336 : Int) * 5 * 25308458183929736108662685731707102864831790475394850383673611953125296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH3)) = N3.frac (5068403006213712614244113643795507168860968201971748936594009948674274336) (25308458183929736108662685731707102864831790475394850383673611953125296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5068403006213712614244113643795507168860968201971748936594009948674274336 : Int) * 25308458183929736108662685731707102864831790475394850383673611953125296875 = (5068403006213712614244113643795507168860968201971748936594009948674274336 : Int) * 25308458183929736108662685731707102864831790475394850383673611953125296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH3)) = q11EdgeS000G020082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 2 3 q11EdgeS000G020082F03LogH3 q11EdgeS000G020082F03LogH2 q11EdgeS000G020082F03LogH3_exact hBridge32
theorem q11EdgeS000G020082F03LogH1_exact : hsum (q11EdgeS000G020082F03LogY ^ 2) 1 5 = q11EdgeS000G020082F03LogH1 := by
  have hBridge1 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt2 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge6 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge8 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogH1 = N3.frac (33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843) (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F03LogH2 = N3.frac (5068403006213712614244113643795507168860968201971748936594009948674274336) (25308458183929736108662685731707102864831790475394850383673611953125296875) := rfl
  have hInt19 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25308458183929736108662685731707102864831790475394850383673611953125296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33411042183593611037123512447964742076245378960413633321426578214056755025317182118785928191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447040826889615633121 : Int) * (5068403006213712614244113643795507168860968201971748936594009948674274336 : Int) * (33411042183593611037123512447964742076245378960413633321426578214056755025317182118785928191796875 : Int) = (12402589083335016997371726860903948839651079491594227829889774162239852521942078814025881882656 : Int) * 1320153204939557377600225 * 25308458183929736108662685731707102864831790475394850383673611953125296875 := rfl
  have hBridge23 : ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH2) = N3.frac (12402589083335016997371726860903948839651079491594227829889774162239852521942078814025881882656) (33411042183593611037123512447964742076245378960413633321426578214056755025317182118785928191796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33411042183593611037123512447964742076245378960413633321426578214056755025317182118785928191796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33411042183593611037123512447964742076245378960413633321426578214056755025317182118785928191796875 + (12402589083335016997371726860903948839651079491594227829889774162239852521942078814025881882656 : Int) * 3) * (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 : Int) = (33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843 : Int) * 3 * 33411042183593611037123512447964742076245378960413633321426578214056755025317182118785928191796875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH2)) = N3.frac (33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843) (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843 : Int) * 100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 = (33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843 : Int) * 100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH2)) = q11EdgeS000G020082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 1 4 q11EdgeS000G020082F03LogH2 q11EdgeS000G020082F03LogH1 q11EdgeS000G020082F03LogH2_exact hBridge32
theorem q11EdgeS000G020082F03LogH0_exact : hsum (q11EdgeS000G020082F03LogY ^ 2) 0 6 = q11EdgeS000G020082F03LogH0 := by
  have hBridge1 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt2 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge6 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge8 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G020082F03LogH0 = N3.frac (44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876) (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G020082F03LogH1 = N3.frac (33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843) (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625) := rfl
  have hInt19 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2447040826889615633121 : Int) * (33448249950843616088115627628547453922764332198888416004916247536543474582883008355228005837444843 : Int) * (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) = (27283077739240969255299518289986409407994231567466290735364252909763402076336573983978226563401048542516365271453815001 : Int) * 1320153204939557377600225 * 100233126550780833111370537343894226228736136881240899964279734642170265075951546356357784575390625 := rfl
  have hBridge23 : ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH1) = N3.frac (27283077739240969255299518289986409407994231567466290735364252909763402076336573983978226563401048542516365271453815001) (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 + (27283077739240969255299518289986409407994231567466290735364252909763402076336573983978226563401048542516365271453815001 : Int) * 1) * (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) = (44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876 : Int) * 1 * 44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH1)) = N3.frac (44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876) (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876 : Int) * 44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 = (44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876 : Int) * 44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G020082F03LogY ^ 2) * q11EdgeS000G020082F03LogH1)) = q11EdgeS000G020082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 0 5 q11EdgeS000G020082F03LogH1 q11EdgeS000G020082F03LogH0 q11EdgeS000G020082F03LogH1_exact hBridge32
theorem q11EdgeS000G020082F03LogP0_exact : (q11EdgeS000G020082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F03LogP0 := by
  have hBridge1 : q11EdgeS000G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G020082F03LogP1_exact : (q11EdgeS000G020082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F03LogP1 := by
  have hBridge1 : q11EdgeS000G020082F03LogP1 = N3.frac (2447040826889615633121) (1320153204939557377600225) := rfl
  have hBridge2 : q11EdgeS000G020082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt4 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge8 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge10 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2447040826889615633121 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1 * 1320153204939557377600225 := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogP0 * (q11EdgeS000G020082F03LogY ^ 2)) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2447040826889615633121 : Int) * 1320153204939557377600225 = (2447040826889615633121 : Int) * 1320153204939557377600225 := rfl
  have hBridge19 : (q11EdgeS000G020082F03LogP0 * (q11EdgeS000G020082F03LogY ^ 2)) = q11EdgeS000G020082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 0 q11EdgeS000G020082F03LogP0 q11EdgeS000G020082F03LogP1 q11EdgeS000G020082F03LogP0_exact hBridge19
theorem q11EdgeS000G020082F03LogP2_exact : (q11EdgeS000G020082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F03LogP2 := by
  have hBridge1 : q11EdgeS000G020082F03LogP2 = N3.frac (5988008808464613824181265570585277672200641) (1742804484512184981644317795544811782579920050625) := rfl
  have hBridge2 : q11EdgeS000G020082F03LogP1 = N3.frac (2447040826889615633121) (1320153204939557377600225) := rfl
  have hBridge3 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt4 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge8 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge10 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge9.trans hBridge8
  have hInt11 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1742804484512184981644317795544811782579920050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2447040826889615633121 : Int) * (2447040826889615633121 : Int) * (1742804484512184981644317795544811782579920050625 : Int) = (5988008808464613824181265570585277672200641 : Int) * 1320153204939557377600225 * 1320153204939557377600225 := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogP1 * (q11EdgeS000G020082F03LogY ^ 2)) = N3.frac (5988008808464613824181265570585277672200641) (1742804484512184981644317795544811782579920050625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1742804484512184981644317795544811782579920050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1742804484512184981644317795544811782579920050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5988008808464613824181265570585277672200641 : Int) * 1742804484512184981644317795544811782579920050625 = (5988008808464613824181265570585277672200641 : Int) * 1742804484512184981644317795544811782579920050625 := rfl
  have hBridge19 : (q11EdgeS000G020082F03LogP1 * (q11EdgeS000G020082F03LogY ^ 2)) = q11EdgeS000G020082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 1 q11EdgeS000G020082F03LogP1 q11EdgeS000G020082F03LogP2 q11EdgeS000G020082F03LogP1_exact hBridge19
theorem q11EdgeS000G020082F03LogP3_exact : (q11EdgeS000G020082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F03LogP3 := by
  have hBridge1 : q11EdgeS000G020082F03LogP3 = N3.frac (14652902026087550651371915126694144728464474901245824344557030561) (2300768925811794191696607793791554805893799134126804580333964723011390625) := rfl
  have hBridge2 : q11EdgeS000G020082F03LogP2 = N3.frac (5988008808464613824181265570585277672200641) (1742804484512184981644317795544811782579920050625) := rfl
  have hBridge3 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt4 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge8 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge10 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge9.trans hBridge8
  have hInt11 : (1742804484512184981644317795544811782579920050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2300768925811794191696607793791554805893799134126804580333964723011390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5988008808464613824181265570585277672200641 : Int) * (2447040826889615633121 : Int) * (2300768925811794191696607793791554805893799134126804580333964723011390625 : Int) = (14652902026087550651371915126694144728464474901245824344557030561 : Int) * 1742804484512184981644317795544811782579920050625 * 1320153204939557377600225 := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogP2 * (q11EdgeS000G020082F03LogY ^ 2)) = N3.frac (14652902026087550651371915126694144728464474901245824344557030561) (2300768925811794191696607793791554805893799134126804580333964723011390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2300768925811794191696607793791554805893799134126804580333964723011390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2300768925811794191696607793791554805893799134126804580333964723011390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14652902026087550651371915126694144728464474901245824344557030561 : Int) * 2300768925811794191696607793791554805893799134126804580333964723011390625 = (14652902026087550651371915126694144728464474901245824344557030561 : Int) * 2300768925811794191696607793791554805893799134126804580333964723011390625 := rfl
  have hBridge19 : (q11EdgeS000G020082F03LogP2 * (q11EdgeS000G020082F03LogY ^ 2)) = q11EdgeS000G020082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 2 q11EdgeS000G020082F03LogP2 q11EdgeS000G020082F03LogP3 q11EdgeS000G020082F03LogP2_exact hBridge19
theorem q11EdgeS000G020082F03LogP4_exact : (q11EdgeS000G020082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F03LogP4 := by
  have hBridge1 : q11EdgeS000G020082F03LogP4 = N3.frac (35856249490249804207247829256123916788377542864337378902584362644037340978815760810881) (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625) := rfl
  have hBridge2 : q11EdgeS000G020082F03LogP3 = N3.frac (14652902026087550651371915126694144728464474901245824344557030561) (2300768925811794191696607793791554805893799134126804580333964723011390625) := rfl
  have hBridge3 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt4 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge8 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge10 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge9.trans hBridge8
  have hInt11 : (2300768925811794191696607793791554805893799134126804580333964723011390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14652902026087550651371915126694144728464474901245824344557030561 : Int) * (2447040826889615633121 : Int) * (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 : Int) = (35856249490249804207247829256123916788377542864337378902584362644037340978815760810881 : Int) * 2300768925811794191696607793791554805893799134126804580333964723011390625 * 1320153204939557377600225 := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogP3 * (q11EdgeS000G020082F03LogY ^ 2)) = N3.frac (35856249490249804207247829256123916788377542864337378902584362644037340978815760810881) (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35856249490249804207247829256123916788377542864337378902584362644037340978815760810881 : Int) * 3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 = (35856249490249804207247829256123916788377542864337378902584362644037340978815760810881 : Int) * 3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 := rfl
  have hBridge19 : (q11EdgeS000G020082F03LogP3 * (q11EdgeS000G020082F03LogY ^ 2)) = q11EdgeS000G020082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 3 q11EdgeS000G020082F03LogP3 q11EdgeS000G020082F03LogP4 q11EdgeS000G020082F03LogP3_exact hBridge19
theorem q11EdgeS000G020082F03LogP5_exact : (q11EdgeS000G020082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F03LogP5 := by
  have hBridge1 : q11EdgeS000G020082F03LogP5 = N3.frac (87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601) (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625) := rfl
  have hBridge2 : q11EdgeS000G020082F03LogP4 = N3.frac (35856249490249804207247829256123916788377542864337378902584362644037340978815760810881) (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625) := rfl
  have hBridge3 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt4 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge8 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge10 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge9.trans hBridge8
  have hInt11 : (3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35856249490249804207247829256123916788377542864337378902584362644037340978815760810881 : Int) * (2447040826889615633121 : Int) * (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 : Int) = (87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601 : Int) * 3037367471235782821556682949814976552385943541855784847402416201277886820483380192616902562890625 * 1320153204939557377600225 := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogP4 * (q11EdgeS000G020082F03LogY ^ 2)) = N3.frac (87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601) (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601 : Int) * 4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 = (87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601 : Int) * 4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 := rfl
  have hBridge19 : (q11EdgeS000G020082F03LogP4 * (q11EdgeS000G020082F03LogY ^ 2)) = q11EdgeS000G020082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 4 q11EdgeS000G020082F03LogP4 q11EdgeS000G020082F03LogP5 q11EdgeS000G020082F03LogP4_exact hBridge19
theorem q11EdgeS000G020082F03LogP6_exact : (q11EdgeS000G020082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F03LogP6 := by
  have hBridge1 : q11EdgeS000G020082F03LogP6 = N3.frac (214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721) (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625) := rfl
  have hBridge2 : q11EdgeS000G020082F03LogP5 = N3.frac (87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601) (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625) := rfl
  have hBridge3 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hInt4 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge8 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge10 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge9.trans hBridge8
  have hInt11 : (4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87741706401781239925255116375889502016826234390721354382090825443716934800334508486911212930291201160789601 : Int) * (2447040826889615633121 : Int) * (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 : Int) = (214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721 : Int) * 4009790401731077547408734210596366336034819239772956979244914711370659069977577843601595245649398709280073503701650390625 * 1320153204939557377600225 := rfl
  have hBridge15 : (q11EdgeS000G020082F03LogP5 * (q11EdgeS000G020082F03LogY ^ 2)) = N3.frac (214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721) (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721 : Int) * 5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 = (214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721 : Int) * 5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 := rfl
  have hBridge19 : (q11EdgeS000G020082F03LogP5 * (q11EdgeS000G020082F03LogY ^ 2)) = q11EdgeS000G020082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03LogY ^ 2) 5 q11EdgeS000G020082F03LogP5 q11EdgeS000G020082F03LogP6 q11EdgeS000G020082F03LogP5_exact hBridge19
def q11EdgeS000G020082F03LogPositive : QI := ⟨((30510555695 : Rat) / 8589934592), ((1952675564481 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082F03LogPositive_exact : logPos q11EdgeS000G020082F03LogArgument q11EdgeS000G020082F03LogK = q11EdgeS000G020082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G020082F03LogArgument q11EdgeS000G020082F03LogK q11EdgeS000G020082F03LogDown q11EdgeS000G020082F03LogUp q11EdgeS000G020082F03LogY q11EdgeS000G020082F03LogH0 q11EdgeS000G020082F03LogP6 q11EdgeS000G020082F03LogPositive
    q11EdgeS000G020082F03LogDown_exact q11EdgeS000G020082F03LogUp_exact q11EdgeS000G020082F03LogY_exact q11EdgeS000G020082F03LogH0_exact q11EdgeS000G020082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F03LogDown = N3.frac (599223387377) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G020082F03LogUp = N3.frac (1198446774755) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G020082F03LogY = N3.frac (49467573489) (1148979201265) := rfl
  have hBridge7 : q11EdgeS000G020082F03LogH0 = N3.frac (44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876) (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875) := rfl
  have hBridge8 : q11EdgeS000G020082F03LogP6 = N3.frac (214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721) (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (599223387377 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 599223387376 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G020082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1148979201265 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1148979201264 rfl
  have hInt15 : (0 : Int) * 1148979201265 ≤ (49467573489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49467573489 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G020082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49467573489 : Int) * (44134977496781093990751375834850016105791005869069993062429426077987013171829692853601525928706786850623324905989608111876 : Int) * (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 : Int) = (2183250242757380027933309970438301899006050181303450193900447799388915619265096315827831602200841953266268190244564955544536563655364 : Int) * 1148979201265 * 44107694419041853021496076316560029696383011637502526771694061825077249769753356279617547702143385802080808540718154296875 := rfl
  have hBridge21 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0) = N3.frac (2183250242757380027933309970438301899006050181303450193900447799388915619265096315827831602200841953266268190244564955544536563655364) (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2183250242757380027933309970438301899006050181303450193900447799388915619265096315827831602200841953266268190244564955544536563655364 : Int) * (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 : Int) = (4366500485514760055866619940876603798012100362606900387800895598777831238530192631655663204401683906532536380489129911089073127310728 : Int) * 1 * 50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) = N3.frac (4366500485514760055866619940876603798012100362606900387800895598777831238530192631655663204401683906532536380489129911089073127310728) (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6082164660941555285763911791849131301599453002837205376436963601900024208600604463056520378323372099400709675257469251743992664616439177543668972867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49467573489 : Int) * (214707537786120646909737974795429006572164608858176666665534174467333242064836437428024286167769527741725792602801837013887974721 : Int) * (6082164660941555285763911791849131301599453002837205376436963601900024208600604463056520378323372099400709675257469251743992664616439177543668972867431640625 : Int) = (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569 : Int) * 1148979201265 * 5293537649981157325161106289409183251965602326918292718341048570068629412493967041571903190880143489923340788505521383054199862845973496337890625 := rfl
  have hBridge31 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) = N3.frac (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569) (6082164660941555285763911791849131301599453002837205376436963601900024208600604463056520378323372099400709675257469251743992664616439177543668972867431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1148979201265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (49467573489 : Int) * (49467573489 : Int) * (1320153204939557377600225 : Int) = (2447040826889615633121 : Int) * 1148979201265 * 1148979201265 := rfl
  have hBridge36 : (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) = N3.frac (2447040826889615633121) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G020082F03LogY ^ 2) = (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogY) := pow_two q11EdgeS000G020082F03LogY
  have hBridge38 : (q11EdgeS000G020082F03LogY ^ 2) = N3.frac (2447040826889615633121) (1320153204939557377600225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1320153204939557377600225 - (2447040826889615633121 : Int) * 1) * (1320153204939557377600225 : Int) = (1317706164112667761967104 : Int) * 1 * 1320153204939557377600225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2)) = N3.frac (1317706164112667761967104) (1320153204939557377600225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6082164660941555285763911791849131301599453002837205376436963601900024208600604463056520378323372099400709675257469251743992664616439177543668972867431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1320153204939557377600225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6070890738198724352285172671911670152998186377404145953901765033350616138696727579222385547136085404807054172335549246182671287027823021030742425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1317706164112667761967104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569 : Int) * 1320153204939557377600225 * (6070890738198724352285172671911670152998186377404145953901765033350616138696727579222385547136085404807054172335549246182671287027823021030742425600000000000 : Int) = (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569 : Int) * 6082164660941555285763911791849131301599453002837205376436963601900024208600604463056520378323372099400709675257469251743992664616439177543668972867431640625 * (1317706164112667761967104 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))) = N3.frac (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569) (6070890738198724352285172671911670152998186377404145953901765033350616138696727579222385547136085404807054172335549246182671287027823021030742425600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6070890738198724352285172671911670152998186377404145953901765033350616138696727579222385547136085404807054172335549246182671287027823021030742425600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569 : Int) * (3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 : Int) = (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569 : Int) * 1 * 6070890738198724352285172671911670152998186377404145953901765033350616138696727579222385547136085404807054172335549246182671287027823021030742425600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2)))) = N3.frac (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569) (3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS000G020082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS000G020082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G020082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G020082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1198446774755 : Int) * 549755813888 - (599223387377 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G020082F03LogUp - q11EdgeS000G020082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1198446774754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (599223387377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1198446774754 : Int) = (1 : Int) * 1099511627776 * (599223387377 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G020082F03LogUp - q11EdgeS000G020082F03LogDown) / q11EdgeS000G020082F03LogDown) = N3.frac (1) (1198446774754) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33389899060092983937568449695514185841490025075722802746459707683428388762832001685723120509248469726438797947845520854004692078653026615669083340800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4366500485514760055866619940876603798012100362606900387800895598777831238530192631655663204401683906532536380489129911089073127310728 : Int) * 3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 - (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569 : Int) * 50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875) * (33389899060092983937568449695514185841490025075722802746459707683428388762832001685723120509248469726438797947845520854004692078653026615669083340800000000000 : Int) = (2876882302681877821132155300865362822731329069254641831288081741611339746511867577099468784737319479742975551676649775046326584346001673964582592008501658597 : Int) * 50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 * 3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) = N3.frac (2876882302681877821132155300865362822731329069254641831288081741611339746511867577099468784737319479742975551676649775046326584346001673964582592008501658597) (33389899060092983937568449695514185841490025075722802746459707683428388762832001685723120509248469726438797947845520854004692078653026615669083340800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G020082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (33389899060092983937568449695514185841490025075722802746459707683428388762832001685723120509248469726438797947845520854004692078653026615669083340800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2876882302681877821132155300865362822731329069254641831288081741611339746511867577099468784737319479742975551676649775046326584346001673964582592008501658597 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 33389899060092983937568449695514185841490025075722802746459707683428388762832001685723120509248469726438797947845520854004692078653026615669083340800000000000) * (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 : Int) = (231635652863486282020932240149444977597096620323666485927803821792029558323474079363279804803075223741083323648230174541149552158877610561133431036685161010394688089 : Int) * 33389899060092983937568449695514185841490025075722802746459707683428388762832001685723120509248469726438797947845520854004692078653026615669083340800000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) + ((q11EdgeS000G020082F03LogK : Rat) * L2.lo)) = N3.frac (231635652863486282020932240149444977597096620323666485927803821792029558323474079363279804803075223741083323648230174541149552158877610561133431036685161010394688089) (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4366500485514760055866619940876603798012100362606900387800895598777831238530192631655663204401683906532536380489129911089073127310728 : Int) * 3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 + (10621060904077167465227684017926914123890816770496794636822368358903754581694922571235741524080905296778644857265872459788703703124441771569 : Int) * 50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875) * (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 : Int) = (575376460536375610959099038112609411548075492729350511377210138508164351320794294596413916405123209385857816291313260835302688839039157863212812149244126623 : Int) * 50678823503231406491244088641532626212974833170772852929560322166720786587374116454207941958486743547377548772099735153508465185546875 * 3035445369099362176142586335955835076499093188702072976950882516675308069348363789611192773568042702403527086167774623091335643513911510515371212800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) = N3.frac (575376460536375610959099038112609411548075492729350511377210138508164351320794294596413916405123209385857816291313260835302688839039157863212812149244126623) (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1198446774754 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((575376460536375610959099038112609411548075492729350511377210138508164351320794294596413916405123209385857816291313260835302688839039157863212812149244126623 : Int) * 1198446774754 + (1 : Int) * 6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000) * (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 : Int) = (575376460541947806531480095167328783607434409770034523904301988399417583330145709328091798688328805348614085172862716157947509824244416042568419189244126623 : Int) * 6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 * 1198446774754 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) + ((q11EdgeS000G020082F03LogUp - q11EdgeS000G020082F03LogDown) / q11EdgeS000G020082F03LogDown)) = N3.frac (575376460541947806531480095167328783607434409770034523904301988399417583330145709328091798688328805348614085172862716157947509824244416042568419189244126623) (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G020082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((575376460541947806531480095167328783607434409770034523904301988399417583330145709328091798688328805348614085172862716157947509824244416042568419189244126623 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000) * (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 : Int) = (231635652863540698450018557864819481532631161784746762719680537272038078213847437777260531663462888888405023798101084998914405585663641831676952451394114345543800231 : Int) * 6677979812018596787513689939102837168298005015144560549291941536685677752566400337144624101849693945287759589569104170800938415730605323133816668160000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) + ((q11EdgeS000G020082F03LogUp - q11EdgeS000G020082F03LogDown) / q11EdgeS000G020082F03LogDown)) + ((q11EdgeS000G020082F03LogK : Rat) * L2.hi)) = N3.frac (231635652863540698450018557864819481532631161784746762719680537272038078213847437777260531663462888888405023798101084998914405585663641831676952451394114345543800231) (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3905351128960 : Int) * 65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 ≤ (231635652863486282020932240149444977597096620323666485927803821792029558323474079363279804803075223741083323648230174541149552158877610561133431036685161010394688089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39492882600763444266549125891095138675990524677908878182920041824831211915499159521232840625835850965676713161407624193814272810995778908774089763712356960188760064 rfl
  have hInt114 : (231635652863486282020932240149444977597096620323666485927803821792029558323474079363279804803075223741083323648230174541149552158877610561133431036685161010394688089 : Int) * 1099511627776 < ((3905351128960 : Int)+1) * 65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25721764000980664986514252420456005545669680548112220931259074744364859886907093771195129118790066468774064080478158724163641405123413699954588636287643039811239935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) + ((q11EdgeS000G020082F03LogK : Rat) * L2.lo))) = N3.frac (3905351128960) 1099511627776 := root129_rdn_cert (3905351128960 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3905351128962 : Int)-1) * 65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 < (231635652863540698450018557864819481532631161784746762719680537272038078213847437777260531663462888888405023798101084998914405585663641831676952451394114345543800231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34109732521473798654812031187645845000466806296890390405325816268519522252907572385292471404915312043573849607697131203397240929021257237801042174736723891774816255 rfl
  have hInt118 : (231635652863540698450018557864819481532631161784746762719680537272038078213847437777260531663462888888405023798101084998914405585663641831676952451394114345543800231 : Int) * 1099511627776 ≤ (3905351128962 : Int) * 65214646601744109253063378311551144221660205226021099114179116569196071802406253292427969744625917434450777241885782917977914216119192608728678400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31104914080270310598251347123905299221193398929130708708853300300676549549498680907135498339710605390876927634188651714580673287097935370927636225263276108225183744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) + ((q11EdgeS000G020082F03LogUp - q11EdgeS000G020082F03LogDown) / q11EdgeS000G020082F03LogDown)) + ((q11EdgeS000G020082F03LogK : Rat) * L2.hi))) = N3.frac (3905351128962) 1099511627776 := root129_rup_cert (3905351128962 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G020082F03LogPositive.lo = N3.frac (30510555695) (8589934592) := rfl
  have hBridge121 : q11EdgeS000G020082F03LogPositive.hi = N3.frac (1952675564481) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3905351128960 : Int) * 8589934592 = (30510555695 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) - ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) + ((q11EdgeS000G020082F03LogK : Rat) * L2.lo))) = q11EdgeS000G020082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3905351128962 : Int) * 549755813888 = (1952675564481 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogH0)) + ((2 : Rat) * ((q11EdgeS000G020082F03LogY * q11EdgeS000G020082F03LogP6) / ((1 : Rat) - (q11EdgeS000G020082F03LogY ^ 2))))) + ((q11EdgeS000G020082F03LogUp - q11EdgeS000G020082F03LogDown) / q11EdgeS000G020082F03LogDown)) + ((q11EdgeS000G020082F03LogK : Rat) * L2.hi))) = q11EdgeS000G020082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G020082F03LogValue : QI := ⟨((30510555695 : Rat) / 8589934592), ((1952675564481 : Rat) / 549755813888)⟩
theorem q11EdgeS000G020082F03LogValue_exact : logI q11EdgeS000G020082F03LogArgument = q11EdgeS000G020082F03LogValue := by
  refine q11LogI082_exact q11EdgeS000G020082F03LogArgument q11EdgeS000G020082F03LogK q11EdgeS000G020082F03LogPositive q11EdgeS000G020082F03LogValue q11EdgeS000G020082F03LogK_exact q11EdgeS000G020082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F03LogArgument = N3.frac (872416066085424792411850879517782448930990601) (25012364679160488783694082801601540025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25012364679160488783694082801601540025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25012364679160488783694082801601540024999999 rfl
  have hInt7 : (0 : Int) * 25012364679160488783694082801601540025000000 < (872416066085424792411850879517782448930990601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 872416066085424792411850879517782448930990600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G020082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F03LogPositive.lo = N3.frac (30510555695) (8589934592) := rfl
  have hBridge10 : q11EdgeS000G020082F03LogPositive.hi = N3.frac (1952675564481) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G020082F03LogValue.lo = N3.frac (30510555695) (8589934592) := rfl
  have hBridge12 : q11EdgeS000G020082F03LogValue.hi = N3.frac (1952675564481) (549755813888) := rfl
  have hInt13 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30510555695 : Int) * 8589934592 = (30510555695 : Int) * 8589934592 := rfl
  have hBridge16 : q11EdgeS000G020082F03LogPositive.lo = q11EdgeS000G020082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952675564481 : Int) * 549755813888 = (1952675564481 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G020082F03LogPositive.hi = q11EdgeS000G020082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G020082F03AtanMagnitude : Rat := ((9845380469405547401983 : Rat) / 60015552850000000000)
def q11EdgeS000G020082F03AtanReduced : Rat := ((60015552850000000000 : Rat) / 9845380469405547401983)
def q11EdgeS000G020082F03AtanRatio : Rat := ((60015552850000000000 : Rat) / 9845380469405547401983)
def q11EdgeS000G020082F03AtanDown : Rat := ((6702412203 : Rat) / 1099511627776)
def q11EdgeS000G020082F03AtanUp : Rat := ((1675603051 : Rat) / 274877906944)
def q11EdgeS000G020082F03AtanIndex : Nat := 0
theorem q11EdgeS000G020082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G020082F03AtanArgument = q11EdgeS000G020082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G020082F03AtanArgument = N3.frac (9845380469405547401983) (60015552850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (0 : Int) * 60015552850000000000 ≤ (9845380469405547401983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9845380469405547401983 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G020082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G020082F03AtanMagnitude = N3.frac (9845380469405547401983) (60015552850000000000) := rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9845380469405547401983 : Int) * 60015552850000000000 = (9845380469405547401983 : Int) * 60015552850000000000 := rfl
  have hBridge11 : q11EdgeS000G020082F03AtanArgument = q11EdgeS000G020082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G020082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G020082F03AtanMagnitude = q11EdgeS000G020082F03AtanReduced := by
  have hBridge1 : q11EdgeS000G020082F03AtanMagnitude = N3.frac (9845380469405547401983) (60015552850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt5 : (1 : Int) * 60015552850000000000 < (9845380469405547401983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9785364916555547401982 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (60015552850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 60015552850000000000 * (9845380469405547401983 : Int) = (60015552850000000000 : Int) * 1 * (9845380469405547401983 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G020082F03AtanMagnitude) = N3.frac (60015552850000000000) (9845380469405547401983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G020082F03AtanReduced = N3.frac (60015552850000000000) (9845380469405547401983) := rfl
  have hInt14 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (60015552850000000000 : Int) * 9845380469405547401983 = (60015552850000000000 : Int) * 9845380469405547401983 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G020082F03AtanMagnitude) = q11EdgeS000G020082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G020082F03AtanIndex_exact : atIdx q11EdgeS000G020082F03AtanReduced = q11EdgeS000G020082F03AtanIndex := by
  have hBridge1 : q11EdgeS000G020082F03AtanReduced = N3.frac (60015552850000000000) (9845380469405547401983) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9845380469405547401983 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9845380469405547401982 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (60015552850000000000 : Int) * 8 < (1 : Int) * 9845380469405547401983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9365256046605547401982 rfl
  have hBridge13 : q11EdgeS000G020082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G020082F03AtanIndex]
theorem q11EdgeS000G020082F03AtanRatio_exact : (q11EdgeS000G020082F03AtanReduced - (q11EdgeS000G020082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G020082F03AtanReduced * ((q11EdgeS000G020082F03AtanIndex : Rat) / 4)) = q11EdgeS000G020082F03AtanRatio := by
  have hBridge1 : q11EdgeS000G020082F03AtanReduced = N3.frac (60015552850000000000) (9845380469405547401983) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G020082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G020082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G020082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((60015552850000000000 : Int) * 1 - (0 : Int) * 9845380469405547401983) * (9845380469405547401983 : Int) = (60015552850000000000 : Int) * 9845380469405547401983 * 1 := rfl
  have hBridge16 : (q11EdgeS000G020082F03AtanReduced - ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (60015552850000000000) (9845380469405547401983) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60015552850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9845380469405547401983 * 1 := rfl
  have hBridge22 : (q11EdgeS000G020082F03AtanReduced * ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G020082F03AtanReduced * ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (60015552850000000000 : Int) * 1 * (9845380469405547401983 : Int) = (60015552850000000000 : Int) * 9845380469405547401983 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F03AtanReduced - ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F03AtanReduced * ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (60015552850000000000) (9845380469405547401983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G020082F03AtanRatio = N3.frac (60015552850000000000) (9845380469405547401983) := rfl
  have hInt35 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9845380469405547401983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (60015552850000000000 : Int) * 9845380469405547401983 = (60015552850000000000 : Int) * 9845380469405547401983 := rfl
  have hBridge38 : ((q11EdgeS000G020082F03AtanReduced - ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G020082F03AtanReduced * ((q11EdgeS000G020082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G020082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G020082F03AtanDown_exact : rdn q11EdgeS000G020082F03AtanRatio = q11EdgeS000G020082F03AtanDown := by
  have hBridge1 : q11EdgeS000G020082F03AtanRatio = N3.frac (60015552850000000000) (9845380469405547401983) := rfl
  have hInt2 : 0 < (9845380469405547401983 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (6702412203 : Int) * 9845380469405547401983 ≤ (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4658446898654194401451 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 < ((6702412203 : Int)+1) * 9845380469405547401983 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5186933570751353000531 rfl
  have hBridge5 : (rdn q11EdgeS000G020082F03AtanRatio) = N3.frac (6702412203) 1099511627776 := root129_rdn_cert (6702412203 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6702412203 : Int) * 1099511627776 = (6702412203 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G020082F03AtanRatio) = q11EdgeS000G020082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G020082F03AtanUp_exact : rup q11EdgeS000G020082F03AtanRatio = q11EdgeS000G020082F03AtanUp := by
  have hBridge1 : q11EdgeS000G020082F03AtanRatio = N3.frac (60015552850000000000) (9845380469405547401983) := rfl
  have hInt2 : 0 < (9845380469405547401983 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((6702412204 : Int)-1) * 9845380469405547401983 < (60015552850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4658446898654194401450 rfl
  have hInt4 : (60015552850000000000 : Int) * 1099511627776 ≤ (6702412204 : Int) * 9845380469405547401983 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5186933570751353000532 rfl
  have hBridge5 : (rup q11EdgeS000G020082F03AtanRatio) = N3.frac (6702412204) 1099511627776 := root129_rup_cert (6702412204 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G020082F03AtanUp = N3.frac (1675603051) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6702412204 : Int) * 274877906944 = (1675603051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G020082F03AtanRatio) = q11EdgeS000G020082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G020082F03AtanH0 : Rat := ((994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G020082F03AtanH1 : Rat := ((822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G020082F03AtanH2 : Rat := ((136043613119110938540281978380521725610203309521592545028712153532042145957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G020082F03AtanH3 : Rat := ((16076053391675624110102373209573420964608589531351 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G020082F03AtanH4 : Rat := ((13297779714796870611949055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G020082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G020082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G020082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G020082F03AtanP1 : Rat := ((44922329338923313209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G020082F03AtanP2 : Rat := ((2018015673234690278358499758565913877681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G020082F03AtanP3 : Rat := ((90653964684157808977914037476923759458637748885597277588329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G020082F03AtanP4 : Rat := ((4072387257420860249111449977861450517586982284071842311351218719347945829937761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G020082F03AtanP5 : Rat := ((182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G020082F03AtanP6 : Rat := ((8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G020082F03AtanH6_exact : hsum (-q11EdgeS000G020082F03AtanDown ^ 2) 6 0 = q11EdgeS000G020082F03AtanH6 := by
  have hBridge1 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge8 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (-44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G020082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G020082F03AtanH5_exact : hsum (-q11EdgeS000G020082F03AtanDown ^ 2) 5 1 = q11EdgeS000G020082F03AtanH5 := by
  have hBridge1 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge8 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (-44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-44922329338923313209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH6)) = q11EdgeS000G020082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F03AtanDown ^ 2) 5 0 q11EdgeS000G020082F03AtanH6 q11EdgeS000G020082F03AtanH5 q11EdgeS000G020082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f6e0c0364a6ff4f9 : q11EdgeS000G020082F03AtanH4 = N3.frac (13297779714796870611949055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanH4_exact : hsum (-q11EdgeS000G020082F03AtanDown ^ 2) 4 2 = q11EdgeS000G020082F03AtanH4 := by
  have hBridge1 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge8 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (-44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F03AtanH4 = N3.frac (13297779714796870611949055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6e0c0364a6ff4f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-44922329338923313209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-44922329338923313209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH5) = N3.frac (-44922329338923313209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-44922329338923313209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297779714796870611949055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH5)) = N3.frac (13297779714796870611949055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297779714796870611949055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297779714796870611949055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH5)) = q11EdgeS000G020082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F03AtanDown ^ 2) 4 1 q11EdgeS000G020082F03AtanH5 q11EdgeS000G020082F03AtanH4 q11EdgeS000G020082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4ec66bbd3aee581c : q11EdgeS000G020082F03AtanH3 = N3.frac (16076053391675624110102373209573420964608589531351) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanH3_exact : hsum (-q11EdgeS000G020082F03AtanDown ^ 2) 3 3 = q11EdgeS000G020082F03AtanH3 := by
  have hBridge1 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge8 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (-44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F03AtanH3 = N3.frac (16076053391675624110102373209573420964608589531351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ec66bbd3aee581c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F03AtanH4 = N3.frac (13297779714796870611949055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6e0c0364a6ff4f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-44922329338923313209 : Int) * (13297779714796870611949055 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-66374137758284305451421472241750229524063055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH4) = N3.frac (-66374137758284305451421472241750229524063055) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-66374137758284305451421472241750229524063055 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16076053391675624110102373209573420964608589531351 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH4)) = N3.frac (16076053391675624110102373209573420964608589531351) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16076053391675624110102373209573420964608589531351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16076053391675624110102373209573420964608589531351 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH4)) = q11EdgeS000G020082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F03AtanDown ^ 2) 3 2 q11EdgeS000G020082F03AtanH4 q11EdgeS000G020082F03AtanH3 q11EdgeS000G020082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2db51a9a125d88aa : q11EdgeS000G020082F03AtanH2 = N3.frac (136043613119110938540281978380521725610203309521592545028712153532042145957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanH2_exact : hsum (-q11EdgeS000G020082F03AtanDown ^ 2) 2 4 = q11EdgeS000G020082F03AtanH2 := by
  have hBridge1 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge8 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (-44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F03AtanH2 = N3.frac (136043613119110938540281978380521725610203309521592545028712153532042145957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2db51a9a125d88aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F03AtanH3 = N3.frac (16076053391675624110102373209573420964608589531351) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4ec66bbd3aee581c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-44922329338923313209 : Int) * (16076053391675624110102373209573420964608589531351 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-722173764930967526385835336600021702590107566022949330304793497915359 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH3) = N3.frac (-722173764930967526385835336600021702590107566022949330304793497915359) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-722173764930967526385835336600021702590107566022949330304793497915359 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136043613119110938540281978380521725610203309521592545028712153532042145957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH3)) = N3.frac (136043613119110938540281978380521725610203309521592545028712153532042145957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136043613119110938540281978380521725610203309521592545028712153532042145957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136043613119110938540281978380521725610203309521592545028712153532042145957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH3)) = q11EdgeS000G020082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F03AtanDown ^ 2) 2 3 q11EdgeS000G020082F03AtanH3 q11EdgeS000G020082F03AtanH2 q11EdgeS000G020082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_85ecbfb646dfddea : q11EdgeS000G020082F03AtanH1 = N3.frac (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanH1_exact : hsum (-q11EdgeS000G020082F03AtanDown ^ 2) 1 5 = q11EdgeS000G020082F03AtanH1 := by
  have hBridge1 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge8 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (-44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F03AtanH1 = N3.frac (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85ecbfb646dfddea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F03AtanH2 = N3.frac (136043613119110938540281978380521725610203309521592545028712153532042145957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2db51a9a125d88aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-44922329338923313209 : Int) * (136043613119110938540281978380521725610203309521592545028712153532042145957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-6111395992993769867857784832086622371349010221033905830882203894510554431991589704572804046013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH2) = N3.frac (-6111395992993769867857784832086622371349010221033905830882203894510554431991589704572804046013) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-6111395992993769867857784832086622371349010221033905830882203894510554431991589704572804046013 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH2)) = N3.frac (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH2)) = q11EdgeS000G020082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F03AtanDown ^ 2) 1 4 q11EdgeS000G020082F03AtanH2 q11EdgeS000G020082F03AtanH1 q11EdgeS000G020082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e830f77d6a4de98c : q11EdgeS000G020082F03AtanH0 = N3.frac (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanH0_exact : hsum (-q11EdgeS000G020082F03AtanDown ^ 2) 0 6 = q11EdgeS000G020082F03AtanH0 := by
  have hBridge1 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge8 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (-44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G020082F03AtanH0 = N3.frac (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e830f77d6a4de98c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G020082F03AtanH1 = N3.frac (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_85ecbfb646dfddea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-44922329338923313209 : Int) * (822336674641571400412479783520781304254927194076648214712118372399871062762250636989726685058443721 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-12313759641907899289704328031701651183127739341914085366030598079892501445250091030366013702834563752704810240860803563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH1) = N3.frac (-12313759641907899289704328031701651183127739341914085366030598079892501445250091030366013702834563752704810240860803563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-12313759641907899289704328031701651183127739341914085366030598079892501445250091030366013702834563752704810240860803563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH1)) = N3.frac (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G020082F03AtanDown ^ 2)) * q11EdgeS000G020082F03AtanH1)) = q11EdgeS000G020082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G020082F03AtanDown ^ 2) 0 5 q11EdgeS000G020082F03AtanH1 q11EdgeS000G020082F03AtanH0 q11EdgeS000G020082F03AtanH1_exact hBridge33
theorem q11EdgeS000G020082F03AtanP0_exact : (q11EdgeS000G020082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G020082F03AtanP0 := by
  have hBridge1 : q11EdgeS000G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G020082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_83f576193c5cdde7 : q11EdgeS000G020082F03AtanP1 = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanP1_exact : (q11EdgeS000G020082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G020082F03AtanP1 := by
  have hBridge1 : q11EdgeS000G020082F03AtanP1 = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83f576193c5cdde7
  have hBridge2 : q11EdgeS000G020082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge10 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (44922329338923313209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03AtanP0 * (q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44922329338923313209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (44922329338923313209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F03AtanP0 * (q11EdgeS000G020082F03AtanDown ^ 2)) = q11EdgeS000G020082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03AtanDown ^ 2) 0 q11EdgeS000G020082F03AtanP0 q11EdgeS000G020082F03AtanP1 q11EdgeS000G020082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ee8d5139a5e929f3 : q11EdgeS000G020082F03AtanP2 = N3.frac (2018015673234690278358499758565913877681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanP2_exact : (q11EdgeS000G020082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G020082F03AtanP2 := by
  have hBridge1 : q11EdgeS000G020082F03AtanP2 = N3.frac (2018015673234690278358499758565913877681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee8d5139a5e929f3
  have hBridge2 : q11EdgeS000G020082F03AtanP1 = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83f576193c5cdde7
  have hBridge3 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge10 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44922329338923313209 : Int) * (44922329338923313209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2018015673234690278358499758565913877681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03AtanP1 * (q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (2018015673234690278358499758565913877681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2018015673234690278358499758565913877681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2018015673234690278358499758565913877681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F03AtanP1 * (q11EdgeS000G020082F03AtanDown ^ 2)) = q11EdgeS000G020082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03AtanDown ^ 2) 1 q11EdgeS000G020082F03AtanP1 q11EdgeS000G020082F03AtanP2 q11EdgeS000G020082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0d459d7d7538d4db : q11EdgeS000G020082F03AtanP3 = N3.frac (90653964684157808977914037476923759458637748885597277588329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanP3_exact : (q11EdgeS000G020082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G020082F03AtanP3 := by
  have hBridge1 : q11EdgeS000G020082F03AtanP3 = N3.frac (90653964684157808977914037476923759458637748885597277588329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d459d7d7538d4db
  have hBridge2 : q11EdgeS000G020082F03AtanP2 = N3.frac (2018015673234690278358499758565913877681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ee8d5139a5e929f3
  have hBridge3 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge10 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2018015673234690278358499758565913877681 : Int) * (44922329338923313209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (90653964684157808977914037476923759458637748885597277588329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03AtanP2 * (q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (90653964684157808977914037476923759458637748885597277588329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90653964684157808977914037476923759458637748885597277588329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (90653964684157808977914037476923759458637748885597277588329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F03AtanP2 * (q11EdgeS000G020082F03AtanDown ^ 2)) = q11EdgeS000G020082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03AtanDown ^ 2) 2 q11EdgeS000G020082F03AtanP2 q11EdgeS000G020082F03AtanP3 q11EdgeS000G020082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_74eb979bfc706d1c : q11EdgeS000G020082F03AtanP4 = N3.frac (4072387257420860249111449977861450517586982284071842311351218719347945829937761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanP4_exact : (q11EdgeS000G020082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G020082F03AtanP4 := by
  have hBridge1 : q11EdgeS000G020082F03AtanP4 = N3.frac (4072387257420860249111449977861450517586982284071842311351218719347945829937761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74eb979bfc706d1c
  have hBridge2 : q11EdgeS000G020082F03AtanP3 = N3.frac (90653964684157808977914037476923759458637748885597277588329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0d459d7d7538d4db
  have hBridge3 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge10 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90653964684157808977914037476923759458637748885597277588329 : Int) * (44922329338923313209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4072387257420860249111449977861450517586982284071842311351218719347945829937761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03AtanP3 * (q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (4072387257420860249111449977861450517586982284071842311351218719347945829937761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4072387257420860249111449977861450517586982284071842311351218719347945829937761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4072387257420860249111449977861450517586982284071842311351218719347945829937761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F03AtanP3 * (q11EdgeS000G020082F03AtanDown ^ 2)) = q11EdgeS000G020082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03AtanDown ^ 2) 3 q11EdgeS000G020082F03AtanP3 q11EdgeS000G020082F03AtanP4 q11EdgeS000G020082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e926de55453b7260 : q11EdgeS000G020082F03AtanP5 = N3.frac (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanP5_exact : (q11EdgeS000G020082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G020082F03AtanP5 := by
  have hBridge1 : q11EdgeS000G020082F03AtanP5 = N3.frac (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e926de55453b7260
  have hBridge2 : q11EdgeS000G020082F03AtanP4 = N3.frac (4072387257420860249111449977861450517586982284071842311351218719347945829937761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74eb979bfc706d1c
  have hBridge3 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge10 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4072387257420860249111449977861450517586982284071842311351218719347945829937761 : Int) * (44922329338923313209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03AtanP4 * (q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F03AtanP4 * (q11EdgeS000G020082F03AtanDown ^ 2)) = q11EdgeS000G020082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03AtanDown ^ 2) 4 q11EdgeS000G020082F03AtanP4 q11EdgeS000G020082F03AtanP5 q11EdgeS000G020082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0409c2cb2c3c38d : q11EdgeS000G020082F03AtanP6 = N3.frac (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanP6_exact : (q11EdgeS000G020082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G020082F03AtanP6 := by
  have hBridge1 : q11EdgeS000G020082F03AtanP6 = N3.frac (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0409c2cb2c3c38d
  have hBridge2 : q11EdgeS000G020082F03AtanP5 = N3.frac (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e926de55453b7260
  have hBridge3 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6702412203 : Int) * (6702412203 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (44922329338923313209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G020082F03AtanDown ^ 2) = (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanDown) := pow_two q11EdgeS000G020082F03AtanDown
  have hBridge10 : (q11EdgeS000G020082F03AtanDown ^ 2) = N3.frac (44922329338923313209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (182941121573494557528797241312352521363135214061434719512255105409254686068069861936130220379185049 : Int) * (44922329338923313209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G020082F03AtanP5 * (q11EdgeS000G020082F03AtanDown ^ 2)) = N3.frac (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G020082F03AtanP5 * (q11EdgeS000G020082F03AtanDown ^ 2)) = q11EdgeS000G020082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G020082F03AtanDown ^ 2) 5 q11EdgeS000G020082F03AtanP5 q11EdgeS000G020082F03AtanP6 q11EdgeS000G020082F03AtanP5_exact hBridge19
def q11EdgeS000G020082F03AtanSeries : QI := ⟨((104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Rat) / (5005 * 2 ^ 520)), ((104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G020082F03AtanShifted : QI := ⟨((104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Rat) / (5005 * 2 ^ 520)), ((104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G020082F03AtanPositive : QI := ⟨((512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673 : Rat) / (95462799072265625 * 2 ^ 520)), ((512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G020082F03AtanValue : QI := ⟨((1720406496991 : Rat) / 1099511627776), ((1720406496993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a82ccfd5d787990a : q11EdgeS000G020082F03AtanSeries.lo = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d18768bd75a879f6 : q11EdgeS000G020082F03AtanSeries.hi = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanSeries_exact : atser q11EdgeS000G020082F03AtanRatio = q11EdgeS000G020082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G020082F03AtanRatio q11EdgeS000G020082F03AtanDown q11EdgeS000G020082F03AtanUp q11EdgeS000G020082F03AtanH0 q11EdgeS000G020082F03AtanP6 q11EdgeS000G020082F03AtanSeries
    q11EdgeS000G020082F03AtanDown_exact q11EdgeS000G020082F03AtanUp_exact q11EdgeS000G020082F03AtanH0_exact q11EdgeS000G020082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F03AtanDown = N3.frac (6702412203) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G020082F03AtanUp = N3.frac (1675603051) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G020082F03AtanH0 = N3.frac (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e830f77d6a4de98c
  have hBridge7 : q11EdgeS000G020082F03AtanP6 = N3.frac (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0409c2cb2c3c38d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (6702412203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6702412203 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G020082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (6702412203 : Int) * (994153889303817899118239176893127869965753602499909138354437821670069441975038609841383094999150230539070016399266924146197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (6663229159329820261539909199081175862497864137486602315297999395166211267750899199997041950320212779795326146185856752651746128841991 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanH0) = N3.frac (6663229159329820261539909199081175862497864137486602315297999395166211267750899199997041950320212779795326146185856752651746128841991) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6702412203 : Int) * (8218141312956531238877299482515308183015896356131936463513143786283319456871686826378829257788705358043850106397012241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (55081370621938296984001920071296186700151501080321924831071159164078944343084125990315807518256451587324585162218183206818776923 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanP6) = N3.frac (55081370621938296984001920071296186700151501080321924831071159164078944343084125990315807518256451587324585162218183206818776923) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (55081370621938296984001920071296186700151501080321924831071159164078944343084125990315807518256451587324585162218183206818776923 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (55081370621938296984001920071296186700151501080321924831071159164078944343084125990315807518256451587324585162218183206818776923 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanP6) / (13 : Rat)) = N3.frac (55081370621938296984001920071296186700151501080321924831071159164078944343084125990315807518256451587324585162218183206818776923) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((6663229159329820261539909199081175862497864137486602315297999395166211267750899199997041950320212779795326146185856752651746128841991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (55081370621938296984001920071296186700151501080321924831071159164078944343084125990315807518256451587324585162218183206818776923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanH0) - ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanP6) / (13 : Rat))) = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((6663229159329820261539909199081175862497864137486602315297999395166211267750899199997041950320212779795326146185856752651746128841991 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (55081370621938296984001920071296186700151501080321924831071159164078944343084125990315807518256451587324585162218183206818776923 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (104719547045397693368465262471698542848171778357463017546602882591308809203078178989565281340424382651710738248288876824021525897451862616757027263270454988763 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanH0) + ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanP6) / (13 : Rat))) = N3.frac (104719547045397693368465262471698542848171778357463017546602882591308809203078178989565281340424382651710738248288876824021525897451862616757027263270454988763) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1675603051 : Int) * 1099511627776 - (6702412203 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G020082F03AtanUp - q11EdgeS000G020082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((104719547045397693368465262471698542848171778357463017546602882591308809203078178989565281340424382651710738248288876824021525897451862616757027263270454988763 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanH0) + ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F03AtanUp - q11EdgeS000G020082F03AtanDown)) = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G020082F03AtanSeries.lo = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a82ccfd5d787990a
  have hBridge52 : q11EdgeS000G020082F03AtanSeries.hi = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d18768bd75a879f6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanH0) - ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanP6) / (13 : Rat))) = q11EdgeS000G020082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanH0) + ((q11EdgeS000G020082F03AtanDown * q11EdgeS000G020082F03AtanP6) / (13 : Rat))) + (q11EdgeS000G020082F03AtanUp - q11EdgeS000G020082F03AtanDown)) = q11EdgeS000G020082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3d9afe59ba249de5 : q11EdgeS000G020082F03AtanShifted.lo = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12949aa1fb90fa8a : q11EdgeS000G020082F03AtanShifted.hi = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanShifted_exact : atanS q11EdgeS000G020082F03AtanReduced = q11EdgeS000G020082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G020082F03AtanReduced q11EdgeS000G020082F03AtanRatio q11EdgeS000G020082F03AtanIndex q11EdgeS000G020082F03AtanSeries q11EdgeS000G020082F03AtanShifted
    q11EdgeS000G020082F03AtanIndex_exact q11EdgeS000G020082F03AtanRatio_exact q11EdgeS000G020082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F03AtanSeries.lo = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a82ccfd5d787990a
  have hBridge5 : q11EdgeS000G020082F03AtanSeries.hi = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d18768bd75a879f6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G020082F03AtanSeries.lo) = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G020082F03AtanSeries.hi) = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G020082F03AtanShifted.lo = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d9afe59ba249de5
  have hBridge17 : q11EdgeS000G020082F03AtanShifted.hi = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12949aa1fb90fa8a
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G020082F03AtanSeries.lo) = q11EdgeS000G020082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G020082F03AtanSeries.hi) = q11EdgeS000G020082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G020082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dd2987f98bb02025 : q11EdgeS000G020082F03AtanPositive.lo = N3.frac (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ca4f0604a8848d6 : q11EdgeS000G020082F03AtanPositive.hi = N3.frac (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G020082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G020082F03AtanPositive_exact : atanP q11EdgeS000G020082F03AtanMagnitude = q11EdgeS000G020082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G020082F03AtanMagnitude q11EdgeS000G020082F03AtanReduced q11EdgeS000G020082F03AtanShifted q11EdgeS000G020082F03AtanPositive
    q11EdgeS000G020082F03AtanReduced_exact q11EdgeS000G020082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F03AtanMagnitude = N3.frac (9845380469405547401983) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (1 : Int) * 60015552850000000000 < (9845380469405547401983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9785364916555547401982 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G020082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G020082F03AtanShifted.lo = N3.frac (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d9afe59ba249de5
  have hBridge24 : q11EdgeS000G020082F03AtanShifted.hi = N3.frac (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12949aa1fb90fa8a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (104719547061022044862796803589763436983286575717734751250641063201358889786003164542358208269126514697543515563943810614284166045043579735031865131228437319643 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F03AtanShifted.hi) = N3.frac (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (104719547045397693368465262429285887469279289679781539091704818832192153371230296869640488784083595507535961235745705034964058175211932041849026194019996758053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F03AtanShifted.lo) = N3.frac (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G020082F03AtanPositive.lo = N3.frac (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd2987f98bb02025
  have hBridge46 : q11EdgeS000G020082F03AtanPositive.hi = N3.frac (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ca4f0604a8848d6
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G020082F03AtanShifted.hi) = q11EdgeS000G020082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G020082F03AtanShifted.lo) = q11EdgeS000G020082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G020082F03AtanValue_exact : atanI q11EdgeS000G020082F03AtanArgument = q11EdgeS000G020082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G020082F03AtanArgument q11EdgeS000G020082F03AtanMagnitude q11EdgeS000G020082F03AtanPositive q11EdgeS000G020082F03AtanValue
    q11EdgeS000G020082F03AtanMagnitude_exact q11EdgeS000G020082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F03AtanArgument = N3.frac (9845380469405547401983) (60015552850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (60015552850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60015552849999999999 rfl
  have hInt7 : (0 : Int) * 60015552850000000000 ≤ (9845380469405547401983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9845380469405547401983 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G020082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G020082F03AtanPositive.lo = N3.frac (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dd2987f98bb02025
  have hBridge10 : q11EdgeS000G020082F03AtanPositive.hi = N3.frac (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ca4f0604a8848d6
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1720406496991 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3579726232924667104232538467643608401121842246395970787316752628681005238024904423617846159841320533102313089875960084977362996587143531495915401118119928901416527748661248 rfl
  have hInt13 : (512699810449966307501619517616733995206372558257961751010431973861945326153627498880971255891018829689973290241876716121492274822433573826939700787610849806097245601930718673 : Int) * 1099511627776 < ((1720406496991 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 324086673617479134084087750184799066735764026562514814639960713317741987782083018520197490081981685597701443991292803023045284383655984313142270210578417671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G020082F03AtanPositive.lo) = N3.frac (1720406496991) 1099511627776 := root129_rdn_cert (1720406496991 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1720406496993 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3579728034289751328786220676534631032359657584286539040994302632938033347449857315633533845389430863189590330358758188948278254214375843923202791096508607319828135344603135 rfl
  have hInt17 : (512699810450264318357870801679746343449565580409650501178088301177508715843069582081536152065779764339291815209680185888079980968027551791901178597746784541725275092000920111 : Int) * 1099511627776 ≤ (1720406496993 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 324086671816114049859534067975908044104526211224624246386283163313484959672658065628181802396433575267614166750810004919074369126028752000714982820600028992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G020082F03AtanPositive.hi) = N3.frac (1720406496993) 1099511627776 := root129_rup_cert (1720406496993 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G020082F03AtanValue.lo = N3.frac (1720406496991) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G020082F03AtanValue.hi = N3.frac (1720406496993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1720406496991 : Int) * 1099511627776 = (1720406496991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G020082F03AtanPositive.lo) = q11EdgeS000G020082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1720406496993 : Int) * 1099511627776 = (1720406496993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G020082F03AtanPositive.hi) = q11EdgeS000G020082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G020082F03 : EV := ⟨⟨((159391364161 : Rat) / 34359738368), ((5100523653159 : Rat) / 1099511627776)⟩, ⟨((30510555695 : Rat) / 17179869184), ((1952675564481 : Rat) / 1099511627776)⟩, ⟨((1720406496991 : Rat) / 1099511627776), ((1720406496993 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G020082F03AtU_exact : edge q11EdgeS000G020082F03U q11EdgeS000G020082Y = q11EdgeS000G020082F03 := by
  refine q11Edge082_exact q11EdgeS000G020082F03U q11EdgeS000G020082Y q11EdgeS000G020082F03LogArgument q11EdgeS000G020082F03AtanArgument q11EdgeS000G020082F03LogValue q11EdgeS000G020082F03AtanValue q11EdgeS000G020082F03
    q11EdgeS000G020082F03LogArgument_exact q11EdgeS000G020082F03AtanArgument_exact q11EdgeS000G020082F03LogValue_exact q11EdgeS000G020082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G020082F03U = N3.frac (29536141408216642205949) (5001236315068554005000) := rfl
  have hBridge5 : q11EdgeS000G020082Y = N3.frac (36009331710000000) (1000247263013710801) := rfl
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
  have hInt17 : 0 < (5001236315068554005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5001236315068554004999 rfl
  have hInt18 : (0 : Int) * 5001236315068554005000 ≤ (29536141408216642205949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29536141408216642205949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G020082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000247263013710801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000247263013710800 rfl
  have hInt22 : (0 : Int) * 1000247263013710801 ≤ (36009331710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36009331710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G020082F03LogValue.lo = N3.frac (30510555695) (8589934592) := rfl
  have hBridge25 : q11EdgeS000G020082F03LogValue.hi = N3.frac (1952675564481) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (30510555695 : Int) * (17179869184 : Int) = (30510555695 : Int) * 2 * 8589934592 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.lo) = N3.frac (30510555695) (17179869184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952675564481 : Int) * (1099511627776 : Int) = (1952675564481 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.hi) = N3.frac (1952675564481) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G020082F03AtanValue.lo = N3.frac (1720406496991) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G020082F03AtanValue.hi = N3.frac (1720406496993) (1099511627776) := rfl
  have hInt38 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((30510555695 : Int) * 1 - (1 : Int) * 17179869184) * (17179869184 : Int) = (13330686511 : Int) * 17179869184 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.lo) - (1 : Rat)) = N3.frac (13330686511) (17179869184) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85920585651147965797939281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29536141408216642205949 : Int) * (13330686511 : Int) * (85920585651147965797939281920000 : Int) = (393737041857502136820557618253939 : Int) * 5001236315068554005000 * 17179869184 := rfl
  have hBridge47 : (q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.lo) - (1 : Rat))) = N3.frac (393737041857502136820557618253939) (85920585651147965797939281920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36009331710000000 : Int) * (1720406496991 : Int) * (8592058565114796579793928192 : Int) = (483989751767094030348515625 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.lo) = N3.frac (483989751767094030348515625) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85920585651147965797939281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85920585651147965797939281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((393737041857502136820557618253939 : Int) * 8592058565114796579793928192 + (483989751767094030348515625 : Int) * 85920585651147965797939281920000) * (85920585651147965797939281920000 : Int) = (398576939375173077124042774503939 : Int) * 85920585651147965797939281920000 * 8592058565114796579793928192 := rfl
  have hBridge57 : ((q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.lo)) = N3.frac (398576939375173077124042774503939) (85920585651147965797939281920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952675564481 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (853163936705 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.hi) - (1 : Rat)) = N3.frac (853163936705) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5001236315068554005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29536141408216642205949 : Int) * (853163936705 : Int) * (1099783496334693962213622808576000 : Int) = (5039834135781934579584780842091609 : Int) * 5001236315068554005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.hi) - (1 : Rat))) = N3.frac (5039834135781934579584780842091609) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000247263013710801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36009331710000000 : Int) * (1720406496993 : Int) * (8592058565114796579793928192 : Int) = (483989751767656676156484375 : Int) * 1000247263013710801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.hi) = N3.frac (483989751767656676156484375) (8592058565114796579793928192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8592058565114796579793928192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1099783496334693962213622808576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5039834135781934579584780842091609 : Int) * 8592058565114796579793928192 + (483989751767656676156484375 : Int) * 1099783496334693962213622808576000) * (1099783496334693962213622808576000 : Int) = (5101784824008194634132810842091609 : Int) * 1099783496334693962213622808576000 * 8592058565114796579793928192 := rfl
  have hBridge77 : ((q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.hi)) = N3.frac (5101784824008194634132810842091609) (1099783496334693962213622808576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85920585651147965797939281920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5100523653152 : Int) * 85920585651147965797939281920000 ≤ (398576939375173077124042774503939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20083216188242768595256201969664 rfl
  have hInt80 : (398576939375173077124042774503939 : Int) * 1099511627776 < ((5100523653152 : Int)+1) * 85920585651147965797939281920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65837369462905197202683079950335 rfl
  have hBridge81 : (rdn ((q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.lo))) = N3.frac (5100523653152) 1099511627776 := root129_rdn_cert (5100523653152 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1099783496334693962213622808576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5100523653159 : Int)-1) * 1099783496334693962213622808576000 < (5101784824008194634132810842091609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232615730642599166514656217923583 rfl
  have hInt84 : (5101784824008194634132810842091609 : Int) * 1099511627776 ≤ (5100523653159 : Int) * 1099783496334693962213622808576000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 867167765692094795698966590652416 rfl
  have hBridge85 : (rup ((q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.hi))) = N3.frac (5100523653159) 1099511627776 := root129_rup_cert (5100523653159 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G020082F03.g.lo = N3.frac (159391364161) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5100523653152 : Int) * 34359738368 = (159391364161 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.lo))) = q11EdgeS000G020082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G020082F03.g.hi = N3.frac (5100523653159) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5100523653159 : Int) * 1099511627776 = (5100523653159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G020082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G020082Y * q11EdgeS000G020082F03AtanValue.hi))) = q11EdgeS000G020082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G020082F03.l.lo = N3.frac (30510555695) (17179869184) := rfl
  have hInt97 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (30510555695 : Int) * 17179869184 = (30510555695 : Int) * 17179869184 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.lo) = q11EdgeS000G020082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G020082F03.l.hi = N3.frac (1952675564481) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952675564481 : Int) * 1099511627776 = (1952675564481 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G020082F03LogValue.hi) = q11EdgeS000G020082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G020082F03.a.lo = N3.frac (1720406496991) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1720406496991 : Int) * 1099511627776 = (1720406496991 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G020082F03AtanValue.lo = q11EdgeS000G020082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G020082F03.a.hi = N3.frac (1720406496993) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1720406496993 : Int) * 1099511627776 = (1720406496993 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G020082F03AtanValue.hi = q11EdgeS000G020082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G020082F03_exact : edge (q11EdgeS000G020082X + frequencyEdge 3) q11EdgeS000G020082Y = q11EdgeS000G020082F03 := by
  rw [q11EdgeS000G020082F03U_exact]
  exact q11EdgeS000G020082F03AtU_exact

end Li2Lean.P0.Q11Data
end
