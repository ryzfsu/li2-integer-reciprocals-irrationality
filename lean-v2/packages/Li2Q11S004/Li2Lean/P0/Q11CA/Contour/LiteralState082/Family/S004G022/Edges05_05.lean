/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G022.Coordinates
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
def q11EdgeS004G022082P05U : Rat := ((3411271787958685413197 : Rat) / 2906972504917396202500)
def q11EdgeS004G022082P05LogArgument : Rat := ((16972286493916139939039429867554702621760809 : Rat) / 8450489144345721088724647912361421006250000)
def q11EdgeS004G022082P05AtanArgument : Rat := ((3411271787958685413197 : Rat) / 2309872568475000000000)
theorem q11EdgeS004G022082P05U_exact : q11EdgeS004G022082X - pinnedEdge 5 = q11EdgeS004G022082P05U := by
  have hBridge1 : q11EdgeS004G022082X = N3.frac (11909745459522814180769) (5813945009834792405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5813945009834792405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11909745459522814180769 : Int) * 32 - (28 : Int) * 5813945009834792405000) * (2906972504917396202500 : Int) = (3411271787958685413197 : Int) * 5813945009834792405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G022082X - pinnedEdge 5) = N3.frac (3411271787958685413197) (2906972504917396202500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G022082P05U = N3.frac (3411271787958685413197) (2906972504917396202500) := rfl
  have hInt9 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3411271787958685413197 : Int) * 2906972504917396202500 = (3411271787958685413197 : Int) * 2906972504917396202500 := rfl
  have hBridge12 : (q11EdgeS004G022082X - pinnedEdge 5) = q11EdgeS004G022082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G022082P05LogArgument_exact : q11EdgeS004G022082P05U ^ 2 + q11EdgeS004G022082Y ^ 2 = q11EdgeS004G022082P05LogArgument := by
  have hBridge1 : q11EdgeS004G022082P05U = N3.frac (3411271787958685413197) (2906972504917396202500) := rfl
  have hInt2 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3411271787958685413197 : Int) * (3411271787958685413197 : Int) * (8450489144345721088724647912361421006250000 : Int) = (11636775211322846375213804867554702621760809 : Int) * 2906972504917396202500 * 2906972504917396202500 := rfl
  have hBridge6 : (q11EdgeS004G022082P05U * q11EdgeS004G022082P05U) = N3.frac (11636775211322846375213804867554702621760809) (8450489144345721088724647912361421006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05U ^ 2) = (q11EdgeS004G022082P05U * q11EdgeS004G022082P05U) := pow_two q11EdgeS004G022082P05U
  have hBridge8 : (q11EdgeS004G022082P05U ^ 2) = N3.frac (11636775211322846375213804867554702621760809) (8450489144345721088724647912361421006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt10 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (923949027390000000 : Int) * (923949027390000000 : Int) * (1352078263095315374195943665977827361 : Int) = (853681805214926970212100000000000000 : Int) * 1162789001966958481 * 1162789001966958481 := rfl
  have hBridge14 : (q11EdgeS004G022082Y * q11EdgeS004G022082Y) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G022082Y ^ 2) = (q11EdgeS004G022082Y * q11EdgeS004G022082Y) := pow_two q11EdgeS004G022082Y
  have hBridge16 : (q11EdgeS004G022082Y ^ 2) = N3.frac (853681805214926970212100000000000000) (1352078263095315374195943665977827361) := hBridge15.trans hBridge14
  have hInt17 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1352078263095315374195943665977827361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11636775211322846375213804867554702621760809 : Int) * 1352078263095315374195943665977827361 + (853681805214926970212100000000000000 : Int) * 8450489144345721088724647912361421006250000) * (8450489144345721088724647912361421006250000 : Int) = (16972286493916139939039429867554702621760809 : Int) * 8450489144345721088724647912361421006250000 * 1352078263095315374195943665977827361 := rfl
  have hBridge21 : ((q11EdgeS004G022082P05U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = N3.frac (16972286493916139939039429867554702621760809) (8450489144345721088724647912361421006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G022082P05LogArgument = N3.frac (16972286493916139939039429867554702621760809) (8450489144345721088724647912361421006250000) := rfl
  have hInt23 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16972286493916139939039429867554702621760809 : Int) * 8450489144345721088724647912361421006250000 = (16972286493916139939039429867554702621760809 : Int) * 8450489144345721088724647912361421006250000 := rfl
  have hBridge26 : ((q11EdgeS004G022082P05U ^ 2) + (q11EdgeS004G022082Y ^ 2)) = q11EdgeS004G022082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G022082P05AtanArgument_exact : q11EdgeS004G022082P05U / q11EdgeS004G022082Y = q11EdgeS004G022082P05AtanArgument := by
  have hBridge1 : q11EdgeS004G022082P05U = N3.frac (3411271787958685413197) (2906972504917396202500) := rfl
  have hBridge2 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
  have hInt3 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (923949027390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3411271787958685413197 : Int) * 1162789001966958481 * (2309872568475000000000 : Int) = (3411271787958685413197 : Int) * 2906972504917396202500 * (923949027390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G022082P05U / q11EdgeS004G022082Y) = N3.frac (3411271787958685413197) (2309872568475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G022082P05AtanArgument = N3.frac (3411271787958685413197) (2309872568475000000000) := rfl
  have hInt10 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3411271787958685413197 : Int) * 2309872568475000000000 = (3411271787958685413197 : Int) * 2309872568475000000000 := rfl
  have hBridge13 : (q11EdgeS004G022082P05U / q11EdgeS004G022082Y) = q11EdgeS004G022082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G022082P05LogK : Int := 1
def q11EdgeS004G022082P05LogDown : Rat := ((1104150661059 : Rat) / 1099511627776)
def q11EdgeS004G022082P05LogUp : Rat := ((276037665265 : Rat) / 274877906944)
def q11EdgeS004G022082P05LogY : Rat := ((4639033283 : Rat) / 2203662288835)
theorem q11EdgeS004G022082P05LogK_exact : logRed q11EdgeS004G022082P05LogArgument = q11EdgeS004G022082P05LogK := by
  have hBridge1 : q11EdgeS004G022082P05LogArgument = N3.frac (16972286493916139939039429867554702621760809) (8450489144345721088724647912361421006250000) := rfl
  have hInt2 : (8450489144345721088724647912361421006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1068486050697781324618581682102039667382089 : Int) * 16972286493916139939039429867554702621760809 + (-2145988363209692623791041073988475742967291 : Int) * 8450489144345721088724647912361421006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G022082P05LogArgument.num = (16972286493916139939039429867554702621760809 : Int) ∧ q11EdgeS004G022082P05LogArgument.den = (8450489144345721088724647912361421006250000 : Nat) := N3.canonical hInt2 (1068486050697781324618581682102039667382089) (-2145988363209692623791041073988475742967291) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 16972286493916139939039429867554702621760809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16972286493916139939039429867554702621760809 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16972286493916139939039429867554702621760809 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8450489144345721088724647912361421006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8450489144345721088724647912361421006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8450489144345721088724647912361421006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16900978288691442177449295824722842012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16972286493916139939039429867554702621760809 : Int) * 1 * (16900978288691442177449295824722842012500000 : Int) = (16972286493916139939039429867554702621760809 : Int) * 8450489144345721088724647912361421006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G022082P05LogArgument / pow2z (1 : Int)) = N3.frac (16972286493916139939039429867554702621760809) (16900978288691442177449295824722842012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (16900978288691442177449295824722842012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16900978288691442177449295824722842012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (16972286493916139939039429867554702621760809 : Int) * 3 ≤ (4 : Int) * 16900978288691442177449295824722842012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16687053673017348892678893696227260184717573 rfl
  have hBridge42 : (q11EdgeS004G022082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (16900978288691442177449295824722842012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16900978288691442177449295824722842012499999 rfl
  have hInt45 : (2 : Int) * 16900978288691442177449295824722842012500000 ≤ (16972286493916139939039429867554702621760809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17114902904365535462219697953218423840282427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G022082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G022082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G022082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16972286493916139939039429867554702621760809 : Int) - (Nat.log2 8450489144345721088724647912361421006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G022082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G022082P05LogDown_exact : rdn (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK) = q11EdgeS004G022082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogArgument = N3.frac (16972286493916139939039429867554702621760809) (8450489144345721088724647912361421006250000) := rfl
  have hInt10 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16900978288691442177449295824722842012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16972286493916139939039429867554702621760809 : Int) * 1 * (16900978288691442177449295824722842012500000 : Int) = (16972286493916139939039429867554702621760809 : Int) * 8450489144345721088724647912361421006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK) = N3.frac (16972286493916139939039429867554702621760809) (16900978288691442177449295824722842012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16900978288691442177449295824722842012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1104150661059 : Int) * 16900978288691442177449295824722842012500000 ≤ (16972286493916139939039429867554702621760809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3892520905134576200288564816749001675130784 rfl
  have hInt18 : (16972286493916139939039429867554702621760809 : Int) * 1099511627776 < ((1104150661059 : Int)+1) * 16900978288691442177449295824722842012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13008457383556865977160731007973840337369215 rfl
  have hBridge19 : (rdn (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK)) = N3.frac (1104150661059) 1099511627776 := root129_rdn_cert (1104150661059 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P05LogDown = N3.frac (1104150661059) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1104150661059 : Int) * 1099511627776 = (1104150661059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK)) = q11EdgeS004G022082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P05LogUp_exact : rup (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK) = q11EdgeS004G022082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G022082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G022082P05LogK]
  have hBridge8 : pow2z q11EdgeS004G022082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogArgument = N3.frac (16972286493916139939039429867554702621760809) (8450489144345721088724647912361421006250000) := rfl
  have hInt10 : (8450489144345721088724647912361421006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16900978288691442177449295824722842012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16972286493916139939039429867554702621760809 : Int) * 1 * (16900978288691442177449295824722842012500000 : Int) = (16972286493916139939039429867554702621760809 : Int) * 8450489144345721088724647912361421006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK) = N3.frac (16972286493916139939039429867554702621760809) (16900978288691442177449295824722842012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (16900978288691442177449295824722842012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1104150661060 : Int)-1) * 16900978288691442177449295824722842012500000 < (16972286493916139939039429867554702621760809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3892520905134576200288564816749001675130783 rfl
  have hInt18 : (16972286493916139939039429867554702621760809 : Int) * 1099511627776 ≤ (1104150661060 : Int) * 16900978288691442177449295824722842012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13008457383556865977160731007973840337369216 rfl
  have hBridge19 : (rup (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK)) = N3.frac (1104150661060) 1099511627776 := root129_rup_cert (1104150661060 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G022082P05LogUp = N3.frac (276037665265) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1104150661060 : Int) * 274877906944 = (276037665265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G022082P05LogArgument / pow2z q11EdgeS004G022082P05LogK)) = q11EdgeS004G022082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G022082P05LogY_exact : logCoordinate q11EdgeS004G022082P05LogDown = q11EdgeS004G022082P05LogY := by
  have hBridge1 : q11EdgeS004G022082P05LogDown = N3.frac (1104150661059) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1104150661059 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (4639033283 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G022082P05LogDown - (1 : Rat)) = N3.frac (4639033283) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1104150661059 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2203662288835 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G022082P05LogDown + (1 : Rat)) = N3.frac (2203662288835) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4639033283 : Int) * 1099511627776 * (2203662288835 : Int) = (4639033283 : Int) * 1099511627776 * (2203662288835 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G022082P05LogDown - (1 : Rat)) / (q11EdgeS004G022082P05LogDown + (1 : Rat))) = N3.frac (4639033283) (2203662288835) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G022082P05LogDown = ((q11EdgeS004G022082P05LogDown - (1 : Rat)) / (q11EdgeS004G022082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G022082P05LogDown = N3.frac (4639033283) (2203662288835) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt23 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4639033283 : Int) * 2203662288835 = (4639033283 : Int) * 2203662288835 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G022082P05LogDown = q11EdgeS004G022082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G022082P05LogH0 : Rat := ((267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516 : Rat) / 267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875)
def q11EdgeS004G022082P05LogH1 : Rat := ((18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569 : Rat) / 55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875)
def q11EdgeS004G022082P05LogH2 : Rat := ((2267445216933692999020314050740921189936785731829448389189546118855193969696 : Rat) / 11337190197120056256398463769054006844409729432945062908353880442109083296875)
def q11EdgeS004G022082P05LogH3 : Rat := ((333517640895760890218113962356399220038127501483689 : Rat) / 2334615439208167499162562266780040451624243275361875)
def q11EdgeS004G022082P05LogH4 : Rat := ((53417596001236827658052276 : Rat) / 480756620840117585600065275)
def q11EdgeS004G022082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P05LogP1 : Rat := ((21520629800781758089 : Rat) / 4856127483233510965657225)
def q11EdgeS004G022082P05LogP2 : Rat := ((463137507022295892853660050109716931921 : Rat) / 23581974133415833324874366331111519713376194700625)
def q11EdgeS004G022082P05LogP3 : Rat := ((9967010835483791748598057631050493512093060394829504058969 : Rat) / 114517072698182386428267310798525321660704337706515786953069499415243265625)
def q11EdgeS004G022082P05LogP4 : Rat := ((214496350410827177465663569704760641943818476776688360255092717250157348750241 : Rat) / 556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625)
def q11EdgeS004G022082P05LogP5 : Rat := ((4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449 : Rat) / 2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625)
def q11EdgeS004G022082P05LogP6 : Rat := ((99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961 : Rat) / 13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625)
theorem q11EdgeS004G022082P05LogH6_exact : hsum (q11EdgeS004G022082P05LogY ^ 2) 6 0 = q11EdgeS004G022082P05LogH6 := by
  have hBridge1 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt2 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge6 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge8 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G022082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G022082P05LogH5_exact : hsum (q11EdgeS004G022082P05LogY ^ 2) 5 1 = q11EdgeS004G022082P05LogH5 := by
  have hBridge1 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt2 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge6 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge8 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21520629800781758089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4856127483233510965657225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH6)) = q11EdgeS004G022082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 5 0 q11EdgeS004G022082P05LogH6 q11EdgeS004G022082P05LogH5 q11EdgeS004G022082P05LogH6_exact hBridge32
theorem q11EdgeS004G022082P05LogH4_exact : hsum (q11EdgeS004G022082P05LogY ^ 2) 4 2 = q11EdgeS004G022082P05LogH4 := by
  have hBridge1 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt2 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge6 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge8 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogH4 = N3.frac (53417596001236827658052276) (480756620840117585600065275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53417402315568620622229475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21520629800781758089 : Int) * (1 : Int) * (53417402315568620622229475 : Int) = (21520629800781758089 : Int) * 4856127483233510965657225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH5) = N3.frac (21520629800781758089) (53417402315568620622229475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53417402315568620622229475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (480756620840117585600065275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53417402315568620622229475 + (21520629800781758089 : Int) * 9) * (480756620840117585600065275 : Int) = (53417596001236827658052276 : Int) * 9 * 53417402315568620622229475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH5)) = N3.frac (53417596001236827658052276) (480756620840117585600065275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (480756620840117585600065275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (480756620840117585600065275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53417596001236827658052276 : Int) * 480756620840117585600065275 = (53417596001236827658052276 : Int) * 480756620840117585600065275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH5)) = q11EdgeS004G022082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 4 1 q11EdgeS004G022082P05LogH5 q11EdgeS004G022082P05LogH4 q11EdgeS004G022082P05LogH5_exact hBridge32
theorem q11EdgeS004G022082P05LogH3_exact : hsum (q11EdgeS004G022082P05LogY ^ 2) 3 3 = q11EdgeS004G022082P05LogH3 := by
  have hBridge1 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt2 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge6 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge8 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogH3 = N3.frac (333517640895760890218113962356399220038127501483689) (2334615439208167499162562266780040451624243275361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P05LogH4 = N3.frac (53417596001236827658052276) (480756620840117585600065275) := rfl
  have hInt19 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (480756620840117585600065275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2334615439208167499162562266780040451624243275361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21520629800781758089 : Int) * (53417596001236827658052276 : Int) * (2334615439208167499162562266780040451624243275361875 : Int) = (1149580308390337747924244964869806092747860564 : Int) * 4856127483233510965657225 * 480756620840117585600065275 := rfl
  have hBridge23 : ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH4) = N3.frac (1149580308390337747924244964869806092747860564) (2334615439208167499162562266780040451624243275361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2334615439208167499162562266780040451624243275361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2334615439208167499162562266780040451624243275361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2334615439208167499162562266780040451624243275361875 + (1149580308390337747924244964869806092747860564 : Int) * 7) * (2334615439208167499162562266780040451624243275361875 : Int) = (333517640895760890218113962356399220038127501483689 : Int) * 7 * 2334615439208167499162562266780040451624243275361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH4)) = N3.frac (333517640895760890218113962356399220038127501483689) (2334615439208167499162562266780040451624243275361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2334615439208167499162562266780040451624243275361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2334615439208167499162562266780040451624243275361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (333517640895760890218113962356399220038127501483689 : Int) * 2334615439208167499162562266780040451624243275361875 = (333517640895760890218113962356399220038127501483689 : Int) * 2334615439208167499162562266780040451624243275361875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH4)) = q11EdgeS004G022082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 3 2 q11EdgeS004G022082P05LogH4 q11EdgeS004G022082P05LogH3 q11EdgeS004G022082P05LogH4_exact hBridge32
theorem q11EdgeS004G022082P05LogH2_exact : hsum (q11EdgeS004G022082P05LogY ^ 2) 2 4 = q11EdgeS004G022082P05LogH2 := by
  have hBridge1 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt2 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge6 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge8 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogH2 = N3.frac (2267445216933692999020314050740921189936785731829448389189546118855193969696) (11337190197120056256398463769054006844409729432945062908353880442109083296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P05LogH3 = N3.frac (333517640895760890218113962356399220038127501483689) (2334615439208167499162562266780040451624243275361875) := rfl
  have hInt19 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2334615439208167499162562266780040451624243275361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21520629800781758089 : Int) * (333517640895760890218113962356399220038127501483689 : Int) * (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) = (7177509681747740621296930119821054839845240435807518770030433377310321 : Int) * 4856127483233510965657225 * 2334615439208167499162562266780040451624243275361875 := rfl
  have hBridge23 : ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH3) = N3.frac (7177509681747740621296930119821054839845240435807518770030433377310321) (11337190197120056256398463769054006844409729432945062908353880442109083296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11337190197120056256398463769054006844409729432945062908353880442109083296875 + (7177509681747740621296930119821054839845240435807518770030433377310321 : Int) * 5) * (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) = (2267445216933692999020314050740921189936785731829448389189546118855193969696 : Int) * 5 * 11337190197120056256398463769054006844409729432945062908353880442109083296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH3)) = N3.frac (2267445216933692999020314050740921189936785731829448389189546118855193969696) (11337190197120056256398463769054006844409729432945062908353880442109083296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2267445216933692999020314050740921189936785731829448389189546118855193969696 : Int) * 11337190197120056256398463769054006844409729432945062908353880442109083296875 = (2267445216933692999020314050740921189936785731829448389189546118855193969696 : Int) * 11337190197120056256398463769054006844409729432945062908353880442109083296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH3)) = q11EdgeS004G022082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 2 3 q11EdgeS004G022082P05LogH3 q11EdgeS004G022082P05LogH2 q11EdgeS004G022082P05LogH3_exact hBridge32
theorem q11EdgeS004G022082P05LogH1_exact : hsum (q11EdgeS004G022082P05LogY ^ 2) 1 5 = q11EdgeS004G022082P05LogH1 := by
  have hBridge1 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt2 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge6 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge8 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogH1 = N3.frac (18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569) (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P05LogH2 = N3.frac (2267445216933692999020314050740921189936785731829448389189546118855193969696) (11337190197120056256398463769054006844409729432945062908353880442109083296875) := rfl
  have hInt19 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11337190197120056256398463769054006844409729432945062908353880442109083296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21520629800781758089 : Int) * (2267445216933692999020314050740921189936785731829448389189546118855193969696 : Int) * (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) = (48796849107183291818470215644360580224092122720168223166472000100566377061673637846273868870944 : Int) * 4856127483233510965657225 * 11337190197120056256398463769054006844409729432945062908353880442109083296875 := rfl
  have hBridge23 : ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH2) = N3.frac (48796849107183291818470215644360580224092122720168223166472000100566377061673637846273868870944) (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 + (48796849107183291818470215644360580224092122720168223166472000100566377061673637846273868870944 : Int) * 3) * (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) = (18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569 : Int) * 3 * 55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH2)) = N3.frac (18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569) (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569 : Int) * 55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 = (18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569 : Int) * 55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH2)) = q11EdgeS004G022082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 1 4 q11EdgeS004G022082P05LogH2 q11EdgeS004G022082P05LogH1 q11EdgeS004G022082P05LogH2_exact hBridge32
theorem q11EdgeS004G022082P05LogH0_exact : hsum (q11EdgeS004G022082P05LogY ^ 2) 0 6 = q11EdgeS004G022082P05LogH0 := by
  have hBridge1 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt2 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge6 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge8 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G022082P05LogH0 = N3.frac (267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516) (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G022082P05LogH1 = N3.frac (18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569) (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875) := rfl
  have hInt19 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (21520629800781758089 : Int) * (18351662429809190805949086434372660767496560971419308848894592459635050578165506095340781275256761569 : Int) * (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) = (394939333380838640523494656441431155260508356634486711128013406049089992960653926584877469838384126646827865108510081641 : Int) * 4856127483233510965657225 * 55054840898880250867971803892471049220749010637889766042014277962904850035365333265108805004163671875 := rfl
  have hBridge23 : ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH1) = N3.frac (394939333380838640523494656441431155260508356634486711128013406049089992960653926584877469838384126646827865108510081641) (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 + (394939333380838640523494656441431155260508356634486711128013406049089992960653926584877469838384126646827865108510081641 : Int) * 1) * (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) = (267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516 : Int) * 1 * 267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH1)) = N3.frac (267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516) (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516 : Int) * 267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 = (267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516 : Int) * 267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G022082P05LogY ^ 2) * q11EdgeS004G022082P05LogH1)) = q11EdgeS004G022082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 0 5 q11EdgeS004G022082P05LogH1 q11EdgeS004G022082P05LogH0 q11EdgeS004G022082P05LogH1_exact hBridge32
theorem q11EdgeS004G022082P05LogP0_exact : (q11EdgeS004G022082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P05LogP0 := by
  have hBridge1 : q11EdgeS004G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G022082P05LogP1_exact : (q11EdgeS004G022082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P05LogP1 := by
  have hBridge1 : q11EdgeS004G022082P05LogP1 = N3.frac (21520629800781758089) (4856127483233510965657225) := rfl
  have hBridge2 : q11EdgeS004G022082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt4 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge8 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge10 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (21520629800781758089 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 1 * 4856127483233510965657225 := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogP0 * (q11EdgeS004G022082P05LogY ^ 2)) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21520629800781758089 : Int) * 4856127483233510965657225 = (21520629800781758089 : Int) * 4856127483233510965657225 := rfl
  have hBridge19 : (q11EdgeS004G022082P05LogP0 * (q11EdgeS004G022082P05LogY ^ 2)) = q11EdgeS004G022082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 0 q11EdgeS004G022082P05LogP0 q11EdgeS004G022082P05LogP1 q11EdgeS004G022082P05LogP0_exact hBridge19
theorem q11EdgeS004G022082P05LogP2_exact : (q11EdgeS004G022082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P05LogP2 := by
  have hBridge1 : q11EdgeS004G022082P05LogP2 = N3.frac (463137507022295892853660050109716931921) (23581974133415833324874366331111519713376194700625) := rfl
  have hBridge2 : q11EdgeS004G022082P05LogP1 = N3.frac (21520629800781758089) (4856127483233510965657225) := rfl
  have hBridge3 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt4 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge8 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge10 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge9.trans hBridge8
  have hInt11 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23581974133415833324874366331111519713376194700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21520629800781758089 : Int) * (21520629800781758089 : Int) * (23581974133415833324874366331111519713376194700625 : Int) = (463137507022295892853660050109716931921 : Int) * 4856127483233510965657225 * 4856127483233510965657225 := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogP1 * (q11EdgeS004G022082P05LogY ^ 2)) = N3.frac (463137507022295892853660050109716931921) (23581974133415833324874366331111519713376194700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23581974133415833324874366331111519713376194700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23581974133415833324874366331111519713376194700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (463137507022295892853660050109716931921 : Int) * 23581974133415833324874366331111519713376194700625 = (463137507022295892853660050109716931921 : Int) * 23581974133415833324874366331111519713376194700625 := rfl
  have hBridge19 : (q11EdgeS004G022082P05LogP1 * (q11EdgeS004G022082P05LogY ^ 2)) = q11EdgeS004G022082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 1 q11EdgeS004G022082P05LogP1 q11EdgeS004G022082P05LogP2 q11EdgeS004G022082P05LogP1_exact hBridge19
theorem q11EdgeS004G022082P05LogP3_exact : (q11EdgeS004G022082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P05LogP3 := by
  have hBridge1 : q11EdgeS004G022082P05LogP3 = N3.frac (9967010835483791748598057631050493512093060394829504058969) (114517072698182386428267310798525321660704337706515786953069499415243265625) := rfl
  have hBridge2 : q11EdgeS004G022082P05LogP2 = N3.frac (463137507022295892853660050109716931921) (23581974133415833324874366331111519713376194700625) := rfl
  have hBridge3 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt4 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge8 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge10 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge9.trans hBridge8
  have hInt11 : (23581974133415833324874366331111519713376194700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (114517072698182386428267310798525321660704337706515786953069499415243265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (463137507022295892853660050109716931921 : Int) * (21520629800781758089 : Int) * (114517072698182386428267310798525321660704337706515786953069499415243265625 : Int) = (9967010835483791748598057631050493512093060394829504058969 : Int) * 23581974133415833324874366331111519713376194700625 * 4856127483233510965657225 := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogP2 * (q11EdgeS004G022082P05LogY ^ 2)) = N3.frac (9967010835483791748598057631050493512093060394829504058969) (114517072698182386428267310798525321660704337706515786953069499415243265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (114517072698182386428267310798525321660704337706515786953069499415243265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (114517072698182386428267310798525321660704337706515786953069499415243265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9967010835483791748598057631050493512093060394829504058969 : Int) * 114517072698182386428267310798525321660704337706515786953069499415243265625 = (9967010835483791748598057631050493512093060394829504058969 : Int) * 114517072698182386428267310798525321660704337706515786953069499415243265625 := rfl
  have hBridge19 : (q11EdgeS004G022082P05LogP2 * (q11EdgeS004G022082P05LogY ^ 2)) = q11EdgeS004G022082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 2 q11EdgeS004G022082P05LogP2 q11EdgeS004G022082P05LogP3 q11EdgeS004G022082P05LogP2_exact hBridge19
theorem q11EdgeS004G022082P05LogP4_exact : (q11EdgeS004G022082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P05LogP4 := by
  have hBridge1 : q11EdgeS004G022082P05LogP4 = N3.frac (214496350410827177465663569704760641943818476776688360255092717250157348750241) (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625) := rfl
  have hBridge2 : q11EdgeS004G022082P05LogP3 = N3.frac (9967010835483791748598057631050493512093060394829504058969) (114517072698182386428267310798525321660704337706515786953069499415243265625) := rfl
  have hBridge3 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt4 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge8 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge10 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge9.trans hBridge8
  have hInt11 : (114517072698182386428267310798525321660704337706515786953069499415243265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9967010835483791748598057631050493512093060394829504058969 : Int) * (21520629800781758089 : Int) * (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 : Int) = (214496350410827177465663569704760641943818476776688360255092717250157348750241 : Int) * 114517072698182386428267310798525321660704337706515786953069499415243265625 * 4856127483233510965657225 := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogP3 * (q11EdgeS004G022082P05LogY ^ 2)) = N3.frac (214496350410827177465663569704760641943818476776688360255092717250157348750241) (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214496350410827177465663569704760641943818476776688360255092717250157348750241 : Int) * 556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 = (214496350410827177465663569704760641943818476776688360255092717250157348750241 : Int) * 556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 := rfl
  have hBridge19 : (q11EdgeS004G022082P05LogP3 * (q11EdgeS004G022082P05LogY ^ 2)) = q11EdgeS004G022082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 3 q11EdgeS004G022082P05LogP3 q11EdgeS004G022082P05LogP4 q11EdgeS004G022082P05LogP3_exact hBridge19
theorem q11EdgeS004G022082P05LogP5_exact : (q11EdgeS004G022082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P05LogP5 := by
  have hBridge1 : q11EdgeS004G022082P05LogP5 = N3.frac (4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449) (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625) := rfl
  have hBridge2 : q11EdgeS004G022082P05LogP4 = N3.frac (214496350410827177465663569704760641943818476776688360255092717250157348750241) (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625) := rfl
  have hBridge3 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt4 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge8 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge10 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge9.trans hBridge8
  have hInt11 : (556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214496350410827177465663569704760641943818476776688360255092717250157348750241 : Int) * (21520629800781758089 : Int) * (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 : Int) = (4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449 : Int) * 556109504029093443110826301944152012330798087251411778202164423867725757932983164294028333375390625 * 4856127483233510965657225 := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogP4 * (q11EdgeS004G022082P05LogY ^ 2)) = N3.frac (4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449) (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449 : Int) * 2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 = (4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449 : Int) * 2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 := rfl
  have hBridge19 : (q11EdgeS004G022082P05LogP4 * (q11EdgeS004G022082P05LogY ^ 2)) = q11EdgeS004G022082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 4 q11EdgeS004G022082P05LogP4 q11EdgeS004G022082P05LogP5 q11EdgeS004G022082P05LogP4_exact hBridge19
theorem q11EdgeS004G022082P05LogP6_exact : (q11EdgeS004G022082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P05LogP6 := by
  have hBridge1 : q11EdgeS004G022082P05LogP6 = N3.frac (99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961) (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625) := rfl
  have hBridge2 : q11EdgeS004G022082P05LogP5 = N3.frac (4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449) (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625) := rfl
  have hBridge3 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hInt4 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge8 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge10 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge9.trans hBridge8
  have hInt11 : (2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4616096550810173855012090514127470088252581810759420248786718704878275129358729565690094942449449 : Int) * (21520629800781758089 : Int) * (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 : Int) = (99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961 : Int) * 2700538646203037567962574686471755508072216607626714533555771123663086695440304003871288647765477529940018818498344228515625 * 4856127483233510965657225 := rfl
  have hBridge15 : (q11EdgeS004G022082P05LogP5 * (q11EdgeS004G022082P05LogY ^ 2)) = N3.frac (99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961) (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961 : Int) * 13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 = (99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961 : Int) * 13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 := rfl
  have hBridge19 : (q11EdgeS004G022082P05LogP5 * (q11EdgeS004G022082P05LogY ^ 2)) = q11EdgeS004G022082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05LogY ^ 2) 5 q11EdgeS004G022082P05LogP5 q11EdgeS004G022082P05LogP6 q11EdgeS004G022082P05LogP5_exact hBridge19
def q11EdgeS004G022082P05LogPositive : QI := ⟨((766752659059 : Rat) / 1099511627776), ((766752659061 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P05LogPositive_exact : logPos q11EdgeS004G022082P05LogArgument q11EdgeS004G022082P05LogK = q11EdgeS004G022082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G022082P05LogArgument q11EdgeS004G022082P05LogK q11EdgeS004G022082P05LogDown q11EdgeS004G022082P05LogUp q11EdgeS004G022082P05LogY q11EdgeS004G022082P05LogH0 q11EdgeS004G022082P05LogP6 q11EdgeS004G022082P05LogPositive
    q11EdgeS004G022082P05LogDown_exact q11EdgeS004G022082P05LogUp_exact q11EdgeS004G022082P05LogY_exact q11EdgeS004G022082P05LogH0_exact q11EdgeS004G022082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P05LogDown = N3.frac (1104150661059) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G022082P05LogUp = N3.frac (276037665265) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G022082P05LogY = N3.frac (4639033283) (2203662288835) := rfl
  have hBridge7 : q11EdgeS004G022082P05LogH0 = N3.frac (267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516) (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875) := rfl
  have hBridge8 : q11EdgeS004G022082P05LogP6 = N3.frac (99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961) (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1104150661059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1104150661058 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G022082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2203662288835 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2203662288834 rfl
  have hInt15 : (0 : Int) * 2203662288835 ≤ (4639033283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4639033283 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G022082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4639033283 : Int) * (267353720913434100066935417455360236730304704663401373308732469256051631938583057037184161006252113848188509859201187133128516 : Int) * (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 : Int) = (1240262809651313952037665929386915304946642619665004282767117759421597769729552613455384691508434327230851706495007950903694537640398028 : Int) * 2203662288835 * 267353325974100719228294893960703795299149444155044738822021341242645582848590096383257576128782275464061863031336078623046875 := rfl
  have hBridge21 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0) = N3.frac (1240262809651313952037665929386915304946642619665004282767117759421597769729552613455384691508434327230851706495007950903694537640398028) (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1240262809651313952037665929386915304946642619665004282767117759421597769729552613455384691508434327230851706495007950903694537640398028 : Int) * (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 : Int) = (2480525619302627904075331858773830609893285239330008565534235518843195539459105226910769383016868654461703412990015901807389075280796056 : Int) * 1 * 589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) = N3.frac (2480525619302627904075331858773830609893285239330008565534235518843195539459105226910769383016868654461703412990015901807389075280796056) (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28899179708120062678879379448037010316148173897889579504702594280112243480556097917905754020856592974264943129371159881477274583219520760706014798036727294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4639033283 : Int) * (99341304994651312425554927393280968732076460562164139742458316416860222904782525724275023004048585731418046229342961 : Int) * (28899179708120062678879379448037010316148173897889579504702594280112243480556097917905754020856592974264943129371159881477274583219520760706014798036727294921875 : Int) = (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963 : Int) * 2203662288835 * 13114159939360789718934065650592585490532914639275523954924408897335707390061204444954701838287944118638250159276774354129695937112313396914306640625 := rfl
  have hBridge31 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) = N3.frac (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963) (28899179708120062678879379448037010316148173897889579504702594280112243480556097917905754020856592974264943129371159881477274583219520760706014798036727294921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2203662288835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4639033283 : Int) * (4639033283 : Int) * (4856127483233510965657225 : Int) = (21520629800781758089 : Int) * 2203662288835 * 2203662288835 := rfl
  have hBridge36 : (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) = N3.frac (21520629800781758089) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G022082P05LogY ^ 2) = (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogY) := pow_two q11EdgeS004G022082P05LogY
  have hBridge38 : (q11EdgeS004G022082P05LogY ^ 2) = N3.frac (21520629800781758089) (4856127483233510965657225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4856127483233510965657225 - (21520629800781758089 : Int) * 1) * (4856127483233510965657225 : Int) = (4856105962603710183899136 : Int) * 1 * 4856127483233510965657225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2)) = N3.frac (4856105962603710183899136) (4856127483233510965657225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (28899179708120062678879379448037010316148173897889579504702594280112243480556097917905754020856592974264943129371159881477274583219520760706014798036727294921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4856127483233510965657225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (28899051637234322546398972427293372831163310682723619051252842281806833470831375384096227129179869709554557959954106311851046787644389460227565132185600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4856105962603710183899136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963 : Int) * 4856127483233510965657225 * (28899051637234322546398972427293372831163310682723619051252842281806833470831375384096227129179869709554557959954106311851046787644389460227565132185600000000000 : Int) = (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963 : Int) * 28899179708120062678879379448037010316148173897889579504702594280112243480556097917905754020856592974264943129371159881477274583219520760706014798036727294921875 * (4856105962603710183899136 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))) = N3.frac (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963) (28899051637234322546398972427293372831163310682723619051252842281806833470831375384096227129179869709554557959954106311851046787644389460227565132185600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28899051637234322546398972427293372831163310682723619051252842281806833470831375384096227129179869709554557959954106311851046787644389460227565132185600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963 : Int) * (14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 : Int) = (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963 : Int) * 1 * 28899051637234322546398972427293372831163310682723619051252842281806833470831375384096227129179869709554557959954106311851046787644389460227565132185600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2)))) = N3.frac (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963) (14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G022082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G022082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G022082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G022082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((276037665265 : Int) * 1099511627776 - (1104150661059 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G022082P05LogUp - q11EdgeS004G022082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1104150661059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1104150661059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1104150661059 : Int) = (1 : Int) * 1099511627776 * (1104150661059 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G022082P05LogUp - q11EdgeS004G022082P05LogDown) / q11EdgeS004G022082P05LogDown) = N3.frac (1) (1104150661059) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (476834352014366322015583045050340651714194626264939714345671897649812752268717693837587747631467850207650206339242754145542271996132426093754824681062400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2480525619302627904075331858773830609893285239330008565534235518843195539459105226910769383016868654461703412990015901807389075280796056 : Int) * 14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 - (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963 : Int) * 589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625) * (476834352014366322015583045050340651714194626264939714345671897649812752268717693837587747631467850207650206339242754145542271996132426093754824681062400000000000 : Int) = (2007615875047792037507248474017927045309471129854213594928991238665976320315542302775783388035945528273736377181944916002691191609575811289421026254157756326157 : Int) * 589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 * 14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) = N3.frac (2007615875047792037507248474017927045309471129854213594928991238665976320315542302775783388035945528273736377181944916002691191609575811289421026254157756326157) (476834352014366322015583045050340651714194626264939714345671897649812752268717693837587747631467850207650206339242754145542271996132426093754824681062400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G022082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (476834352014366322015583045050340651714194626264939714345671897649812752268717693837587747631467850207650206339242754145542271996132426093754824681062400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2007615875047792037507248474017927045309471129854213594928991238665976320315542302775783388035945528273736377181944916002691191609575811289421026254157756326157 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 476834352014366322015583045050340651714194626264939714345671897649812752268717693837587747631467850207650206339242754145542271996132426093754824681062400000000000) * (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 : Int) = (3247304712577483265712105465006586084733766492792082528501146051445519116286150104332252016279788189968352203106022322036619193711158836024038466032240133571603817463717 : Int) * 476834352014366322015583045050340651714194626264939714345671897649812752268717693837587747631467850207650206339242754145542271996132426093754824681062400000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) + ((q11EdgeS004G022082P05LogK : Rat) * L2.lo)) = N3.frac (3247304712577483265712105465006586084733766492792082528501146051445519116286150104332252016279788189968352203106022322036619193711158836024038466032240133571603817463717) (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2480525619302627904075331858773830609893285239330008565534235518843195539459105226910769383016868654461703412990015901807389075280796056 : Int) * 14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 + (460847620246841575321780767922078844518585010248716334774327178097959876414085076711715512761372032957127215244754647300770963 : Int) * 589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625) * (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 : Int) = (401523175009558407501449694803591492250481484279636966491934819173942909385243743610775698725939998725115941359401577845306688432750196337125436012175921441943 : Int) * 589156442243736646865444020919788144096394977635423901764360330543984948210826671048642645585306607870514026873668334346576991743994140625 * 14449525818617161273199486213646686415581655341361809525626421140903416735415687692048113564589934854777278979977053155925523393822194730113782566092800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) = N3.frac (401523175009558407501449694803591492250481484279636966491934819173942909385243743610775698725939998725115941359401577845306688432750196337125436012175921441943) (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1104150661059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((401523175009558407501449694803591492250481484279636966491934819173942909385243743610775698725939998725115941359401577845306688432750196337125436012175921441943 : Int) * 1104150661059 + (1 : Int) * 95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000) * (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 : Int) = (401523175095929655344933402848349951382017865485569404693715625801770768774552850540499577647445114474826811851102619274867712247383726673945210762895921441943 : Int) * 95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 * 1104150661059 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) + ((q11EdgeS004G022082P05LogUp - q11EdgeS004G022082P05LogDown) / q11EdgeS004G022082P05LogDown)) = N3.frac (401523175095929655344933402848349951382017865485569404693715625801770768774552850540499577647445114474826811851102619274867712247383726673945210762895921441943) (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G022082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((401523175095929655344933402848349951382017865485569404693715625801770768774552850540499577647445114474826811851102619274867712247383726673945210762895921441943 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000) * (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 : Int) = (3247304712581700611802869653407349649515174708052082275378624386568642331500045552062491540229690511627902842067985564522745146601457523291869006066971132370210388017243 : Int) * 95366870402873264403116609010068130342838925252987942869134379529962550453743538767517549526293570041530041267848550829108454399226485218750964936212480000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) + ((q11EdgeS004G022082P05LogUp - q11EdgeS004G022082P05LogDown) / q11EdgeS004G022082P05LogDown)) + ((q11EdgeS004G022082P05LogK : Rat) * L2.hi)) = N3.frac (3247304712581700611802869653407349649515174708052082275378624386568642331500045552062491540229690511627902842067985564522745146601457523291869006066971132370210388017243) (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (766752659059 : Int) * 4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 ≤ (3247304712577483265712105465006586084733766492792082528501146051445519116286150104332252016279788189968352203106022322036619193711158836024038466032240133571603817463717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3609579071543264779833872433738242666355644157578369727428341255999321161471726195231916456208127039269773036141510152095743554114006947122245848245777990507054489403392 rfl
  have hInt114 : (3247304712577483265712105465006586084733766492792082528501146051445519116286150104332252016279788189968352203106022322036619193711158836024038466032240133571603817463717 : Int) * 1099511627776 < ((766752659059 : Int)+1) * 4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047006397347031333599555740581490260540787739540182170478610869487131497402470033650776391755426185414311010140157368856817695848223776449578611530222009492945510596607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) + ((q11EdgeS004G022082P05LogK : Rat) * L2.lo))) = N3.frac (766752659059) 1099511627776 := root129_rdn_cert (766752659059 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((766752659061 : Int)-1) * 4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 < (3247304712581700611802869653407349649515174708052082275378624386568642331500045552062491540229690511627902842067985564522745146601457523291869006066971132370210388017243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3590014667803851694691529613537082121520537011063995314921028867357820250349513482877662372338638556354780684459190189714583900840099377262637451811988780423416085741567 rfl
  have hInt118 : (3247304712581700611802869653407349649515174708052082275378624386568642331500045552062491540229690511627902842067985564522745146601457523291869006066971132370210388017243 : Int) * 1099511627776 ≤ (766752659061 : Int) * 4656585468890296113433428174319732926896431897118551897906952125486452658874196228882692847963553224684084046281667520952561249962230723571824459776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1066570801086444418741898560782650805375894886054556582985923258128632408524682746005030475624914668329303361822477331237977349122131346309187007964011219576583914258432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) + ((q11EdgeS004G022082P05LogUp - q11EdgeS004G022082P05LogDown) / q11EdgeS004G022082P05LogDown)) + ((q11EdgeS004G022082P05LogK : Rat) * L2.hi))) = N3.frac (766752659061) 1099511627776 := root129_rup_cert (766752659061 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G022082P05LogPositive.lo = N3.frac (766752659059) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G022082P05LogPositive.hi = N3.frac (766752659061) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (766752659059 : Int) * 1099511627776 = (766752659059 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) - ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) + ((q11EdgeS004G022082P05LogK : Rat) * L2.lo))) = q11EdgeS004G022082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (766752659061 : Int) * 1099511627776 = (766752659061 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogH0)) + ((2 : Rat) * ((q11EdgeS004G022082P05LogY * q11EdgeS004G022082P05LogP6) / ((1 : Rat) - (q11EdgeS004G022082P05LogY ^ 2))))) + ((q11EdgeS004G022082P05LogUp - q11EdgeS004G022082P05LogDown) / q11EdgeS004G022082P05LogDown)) + ((q11EdgeS004G022082P05LogK : Rat) * L2.hi))) = q11EdgeS004G022082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G022082P05LogValue : QI := ⟨((766752659059 : Rat) / 1099511627776), ((766752659061 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G022082P05LogValue_exact : logI q11EdgeS004G022082P05LogArgument = q11EdgeS004G022082P05LogValue := by
  refine q11LogI082_exact q11EdgeS004G022082P05LogArgument q11EdgeS004G022082P05LogK q11EdgeS004G022082P05LogPositive q11EdgeS004G022082P05LogValue q11EdgeS004G022082P05LogK_exact q11EdgeS004G022082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P05LogArgument = N3.frac (16972286493916139939039429867554702621760809) (8450489144345721088724647912361421006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8450489144345721088724647912361421006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8450489144345721088724647912361421006249999 rfl
  have hInt7 : (0 : Int) * 8450489144345721088724647912361421006250000 < (16972286493916139939039429867554702621760809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16972286493916139939039429867554702621760808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G022082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P05LogPositive.lo = N3.frac (766752659059) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G022082P05LogPositive.hi = N3.frac (766752659061) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G022082P05LogValue.lo = N3.frac (766752659059) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G022082P05LogValue.hi = N3.frac (766752659061) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (766752659059 : Int) * 1099511627776 = (766752659059 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G022082P05LogPositive.lo = q11EdgeS004G022082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (766752659061 : Int) * 1099511627776 = (766752659061 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G022082P05LogPositive.hi = q11EdgeS004G022082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G022082P05AtanMagnitude : Rat := ((3411271787958685413197 : Rat) / 2309872568475000000000)
def q11EdgeS004G022082P05AtanReduced : Rat := ((2309872568475000000000 : Rat) / 3411271787958685413197)
def q11EdgeS004G022082P05AtanRatio : Rat := ((-994325089976056239591 : Rat) / 20574704857259741652788)
def q11EdgeS004G022082P05AtanDown : Rat := ((-26568351911 : Rat) / 549755813888)
def q11EdgeS004G022082P05AtanUp : Rat := ((-53136703821 : Rat) / 1099511627776)
def q11EdgeS004G022082P05AtanIndex : Nat := 3
theorem q11EdgeS004G022082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G022082P05AtanArgument = q11EdgeS004G022082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS004G022082P05AtanArgument = N3.frac (3411271787958685413197) (2309872568475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt5 : (0 : Int) * 2309872568475000000000 ≤ (3411271787958685413197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3411271787958685413197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G022082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G022082P05AtanMagnitude = N3.frac (3411271787958685413197) (2309872568475000000000) := rfl
  have hInt8 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3411271787958685413197 : Int) * 2309872568475000000000 = (3411271787958685413197 : Int) * 2309872568475000000000 := rfl
  have hBridge11 : q11EdgeS004G022082P05AtanArgument = q11EdgeS004G022082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G022082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS004G022082P05AtanMagnitude = q11EdgeS004G022082P05AtanReduced := by
  have hBridge1 : q11EdgeS004G022082P05AtanMagnitude = N3.frac (3411271787958685413197) (2309872568475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt5 : (1 : Int) * 2309872568475000000000 < (3411271787958685413197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101399219483685413196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2309872568475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2309872568475000000000 * (3411271787958685413197 : Int) = (2309872568475000000000 : Int) * 1 * (3411271787958685413197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G022082P05AtanMagnitude) = N3.frac (2309872568475000000000) (3411271787958685413197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G022082P05AtanReduced = N3.frac (2309872568475000000000) (3411271787958685413197) := rfl
  have hInt14 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2309872568475000000000 : Int) * 3411271787958685413197 = (2309872568475000000000 : Int) * 3411271787958685413197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G022082P05AtanMagnitude) = q11EdgeS004G022082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G022082P05AtanIndex_exact : atIdx q11EdgeS004G022082P05AtanReduced = q11EdgeS004G022082P05AtanIndex := by
  have hBridge1 : q11EdgeS004G022082P05AtanReduced = N3.frac (2309872568475000000000) (3411271787958685413197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3411271787958685413197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3411271787958685413196 rfl
  have hInt12 : (1 : Int) * 3411271787958685413197 ≤ (2309872568475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15067708759841314586803 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (3411271787958685413197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3411271787958685413196 rfl
  have hInt24 : (3 : Int) * 3411271787958685413197 ≤ (2309872568475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8245165183923943760409 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P05AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (3411271787958685413197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3411271787958685413196 rfl
  have hInt36 : (5 : Int) * 3411271787958685413197 ≤ (2309872568475000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1422621608006572934015 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G022082P05AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G022082P05AtanIndex]
theorem q11EdgeS004G022082P05AtanRatio_exact : (q11EdgeS004G022082P05AtanReduced - (q11EdgeS004G022082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS004G022082P05AtanReduced * ((q11EdgeS004G022082P05AtanIndex : Rat) / 4)) = q11EdgeS004G022082P05AtanRatio := by
  have hBridge1 : q11EdgeS004G022082P05AtanReduced = N3.frac (2309872568475000000000) (3411271787958685413197) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G022082P05AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G022082P05AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G022082P05AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13645087151834741652788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2309872568475000000000 : Int) * 4 - (3 : Int) * 3411271787958685413197) * (13645087151834741652788 : Int) = (-994325089976056239591 : Int) * 3411271787958685413197 * 4 := rfl
  have hBridge16 : (q11EdgeS004G022082P05AtanReduced - ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-994325089976056239591) (13645087151834741652788) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2309872568475000000000 : Int) * (3 : Int) * (3411271787958685413197 : Int) = (1732404426356250000000 : Int) * 3411271787958685413197 * 4 := rfl
  have hBridge22 : (q11EdgeS004G022082P05AtanReduced * ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1732404426356250000000) (3411271787958685413197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3411271787958685413197 + (1732404426356250000000 : Int) * 1) * (3411271787958685413197 : Int) = (5143676214314935413197 : Int) * 1 * 3411271787958685413197 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G022082P05AtanReduced * ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5143676214314935413197) (3411271787958685413197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13645087151834741652788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3411271787958685413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20574704857259741652788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5143676214314935413197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-994325089976056239591 : Int) * 3411271787958685413197 * (20574704857259741652788 : Int) = (-994325089976056239591 : Int) * 13645087151834741652788 * (5143676214314935413197 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G022082P05AtanReduced - ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P05AtanReduced * ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-994325089976056239591) (20574704857259741652788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G022082P05AtanRatio = N3.frac (-994325089976056239591) (20574704857259741652788) := rfl
  have hInt35 : (20574704857259741652788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20574704857259741652788 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-994325089976056239591 : Int) * 20574704857259741652788 = (-994325089976056239591 : Int) * 20574704857259741652788 := rfl
  have hBridge38 : ((q11EdgeS004G022082P05AtanReduced - ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G022082P05AtanReduced * ((q11EdgeS004G022082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G022082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G022082P05AtanDown_exact : rdn q11EdgeS004G022082P05AtanRatio = q11EdgeS004G022082P05AtanDown := by
  have hBridge1 : q11EdgeS004G022082P05AtanRatio = N3.frac (-994325089976056239591) (20574704857259741652788) := rfl
  have hInt2 : 0 < (20574704857259741652788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-53136703822 : Int) * 20574704857259741652788 ≤ (-994325089976056239591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7184421870810850076120 rfl
  have hInt4 : (-994325089976056239591 : Int) * 1099511627776 < ((-53136703822 : Int)+1) * 20574704857259741652788 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13390282986448891576667 rfl
  have hBridge5 : (rdn q11EdgeS004G022082P05AtanRatio) = N3.frac (-53136703822) 1099511627776 := root129_rdn_cert (-53136703822 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53136703822 : Int) * 549755813888 = (-26568351911 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G022082P05AtanRatio) = q11EdgeS004G022082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G022082P05AtanUp_exact : rup q11EdgeS004G022082P05AtanRatio = q11EdgeS004G022082P05AtanUp := by
  have hBridge1 : q11EdgeS004G022082P05AtanRatio = N3.frac (-994325089976056239591) (20574704857259741652788) := rfl
  have hInt2 : 0 < (20574704857259741652788 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-53136703821 : Int)-1) * 20574704857259741652788 < (-994325089976056239591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7184421870810850076119 rfl
  have hInt4 : (-994325089976056239591 : Int) * 1099511627776 ≤ (-53136703821 : Int) * 20574704857259741652788 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13390282986448891576668 rfl
  have hBridge5 : (rup q11EdgeS004G022082P05AtanRatio) = N3.frac (-53136703821) 1099511627776 := root129_rup_cert (-53136703821 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G022082P05AtanUp = N3.frac (-53136703821) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-53136703821 : Int) * 1099511627776 = (-53136703821 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G022082P05AtanRatio) = q11EdgeS004G022082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G022082P05AtanH0 : Rat := ((8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G022082P05AtanH1 : Rat := ((9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G022082P05AtanH2 : Rat := ((19099782350708533621239581554749388638193905444040974560713386062097628117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G022082P05AtanH3 : Rat := ((9026645720100709241517378724445671372352363035999 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G022082P05AtanH4 : Rat := ((3318193108030829594274695 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G022082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G022082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G022082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G022082P05AtanP1 : Rat := ((705877323266737351921 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G022082P05AtanP2 : Rat := ((498262795502214024907357589875827402390241 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G022082P05AtanP3 : Rat := ((351712408372504575107676216841656650082166078927263990193002961 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G022082P05AtanP4 : Rat := ((248265813381681152729298144405634918565361998840200504072525460555535126520052038081 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G022082P05AtanP5 : Rat := ((175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G022082P05AtanP6 : Rat := ((123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G022082P05AtanH6_exact : hsum (-q11EdgeS004G022082P05AtanDown ^ 2) 6 0 = q11EdgeS004G022082P05AtanH6 := by
  have hBridge1 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge8 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (-705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G022082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G022082P05AtanH5_exact : hsum (-q11EdgeS004G022082P05AtanDown ^ 2) 5 1 = q11EdgeS004G022082P05AtanH5 := by
  have hBridge1 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge8 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (-705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-705877323266737351921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH6)) = q11EdgeS004G022082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P05AtanDown ^ 2) 5 0 q11EdgeS004G022082P05AtanH6 q11EdgeS004G022082P05AtanH5 q11EdgeS004G022082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_316cf5d3b4982e14 : q11EdgeS004G022082P05AtanH4 = N3.frac (3318193108030829594274695) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanH4_exact : hsum (-q11EdgeS004G022082P05AtanDown ^ 2) 4 2 = q11EdgeS004G022082P05AtanH4 := by
  have hBridge1 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge8 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (-705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P05AtanH4 = N3.frac (3318193108030829594274695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_316cf5d3b4982e14
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-705877323266737351921 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-705877323266737351921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH5) = N3.frac (-705877323266737351921) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-705877323266737351921 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318193108030829594274695 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH5)) = N3.frac (3318193108030829594274695) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318193108030829594274695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318193108030829594274695 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH5)) = q11EdgeS004G022082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P05AtanDown ^ 2) 4 1 q11EdgeS004G022082P05AtanH5 q11EdgeS004G022082P05AtanH4 q11EdgeS004G022082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c4c691d8a15d7a1d : q11EdgeS004G022082P05AtanH3 = N3.frac (9026645720100709241517378724445671372352363035999) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanH3_exact : hsum (-q11EdgeS004G022082P05AtanDown ^ 2) 3 3 = q11EdgeS004G022082P05AtanH3 := by
  have hBridge1 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge8 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (-705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P05AtanH3 = N3.frac (9026645720100709241517378724445671372352363035999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4c691d8a15d7a1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P05AtanH4 = N3.frac (3318193108030829594274695) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_316cf5d3b4982e14
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-705877323266737351921 : Int) * (3318193108030829594274695 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2342237269178937838274453998047115966959939095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH4) = N3.frac (-2342237269178937838274453998047115966959939095) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2342237269178937838274453998047115966959939095 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9026645720100709241517378724445671372352363035999 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH4)) = N3.frac (9026645720100709241517378724445671372352363035999) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9026645720100709241517378724445671372352363035999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9026645720100709241517378724445671372352363035999 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH4)) = q11EdgeS004G022082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P05AtanDown ^ 2) 3 2 q11EdgeS004G022082P05AtanH4 q11EdgeS004G022082P05AtanH3 q11EdgeS004G022082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab3a459996befe37 : q11EdgeS004G022082P05AtanH2 = N3.frac (19099782350708533621239581554749388638193905444040974560713386062097628117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanH2_exact : hsum (-q11EdgeS004G022082P05AtanDown ^ 2) 2 4 = q11EdgeS004G022082P05AtanH2 := by
  have hBridge1 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge8 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (-705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P05AtanH2 = N3.frac (19099782350708533621239581554749388638193905444040974560713386062097628117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab3a459996befe37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P05AtanH3 = N3.frac (9026645720100709241517378724445671372352363035999) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c4c691d8a15d7a1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-705877323266737351921 : Int) * (9026645720100709241517378724445671372352363035999 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6371704518981839505912339096505183200113725363067394039426217254804079 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH3) = N3.frac (-6371704518981839505912339096505183200113725363067394039426217254804079) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6371704518981839505912339096505183200113725363067394039426217254804079 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19099782350708533621239581554749388638193905444040974560713386062097628117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH3)) = N3.frac (19099782350708533621239581554749388638193905444040974560713386062097628117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19099782350708533621239581554749388638193905444040974560713386062097628117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19099782350708533621239581554749388638193905444040974560713386062097628117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH3)) = q11EdgeS004G022082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P05AtanDown ^ 2) 2 3 q11EdgeS004G022082P05AtanH3 q11EdgeS004G022082P05AtanH2 q11EdgeS004G022082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4558dc57094dd737 : q11EdgeS004G022082P05AtanH1 = N3.frac (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanH1_exact : hsum (-q11EdgeS004G022082P05AtanDown ^ 2) 1 5 = q11EdgeS004G022082P05AtanH1 := by
  have hBridge1 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge8 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (-705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P05AtanH1 = N3.frac (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4558dc57094dd737
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P05AtanH2 = N3.frac (19099782350708533621239581554749388638193905444040974560713386062097628117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ab3a459996befe37
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-705877323266737351921 : Int) * (19099782350708533621239581554749388638193905444040974560713386062097628117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-13482103240695412232311538545733119173238897535900296123492021127523800338738762181503613562757 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH2) = N3.frac (-13482103240695412232311538545733119173238897535900296123492021127523800338738762181503613562757) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-13482103240695412232311538545733119173238897535900296123492021127523800338738762181503613562757 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH2)) = N3.frac (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH2)) = q11EdgeS004G022082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P05AtanDown ^ 2) 1 4 q11EdgeS004G022082P05AtanH2 q11EdgeS004G022082P05AtanH1 q11EdgeS004G022082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1b39745420b22e15 : q11EdgeS004G022082P05AtanH0 = N3.frac (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanH0_exact : hsum (-q11EdgeS004G022082P05AtanDown ^ 2) 0 6 = q11EdgeS004G022082P05AtanH0 := by
  have hBridge1 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge8 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (-705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G022082P05AtanH0 = N3.frac (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1b39745420b22e15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G022082P05AtanH1 = N3.frac (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4558dc57094dd737
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-705877323266737351921 : Int) * (9623490656480598123573352799836425835381931896690404193286012107914131603085635594367407364608123 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6793003825078981618852902089479248758395296159091221853517068158568279446891145743766940460014809950880573064906254283 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH1) = N3.frac (-6793003825078981618852902089479248758395296159091221853517068158568279446891145743766940460014809950880573064906254283) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6793003825078981618852902089479248758395296159091221853517068158568279446891145743766940460014809950880573064906254283 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH1)) = N3.frac (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G022082P05AtanDown ^ 2)) * q11EdgeS004G022082P05AtanH1)) = q11EdgeS004G022082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G022082P05AtanDown ^ 2) 0 5 q11EdgeS004G022082P05AtanH1 q11EdgeS004G022082P05AtanH0 q11EdgeS004G022082P05AtanH1_exact hBridge33
theorem q11EdgeS004G022082P05AtanP0_exact : (q11EdgeS004G022082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G022082P05AtanP0 := by
  have hBridge1 : q11EdgeS004G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G022082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_efb5e2c5bcb8dd5e : q11EdgeS004G022082P05AtanP1 = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanP1_exact : (q11EdgeS004G022082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G022082P05AtanP1 := by
  have hBridge1 : q11EdgeS004G022082P05AtanP1 = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_efb5e2c5bcb8dd5e
  have hBridge2 : q11EdgeS004G022082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge10 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (705877323266737351921 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05AtanP0 * (q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (705877323266737351921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (705877323266737351921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P05AtanP0 * (q11EdgeS004G022082P05AtanDown ^ 2)) = q11EdgeS004G022082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05AtanDown ^ 2) 0 q11EdgeS004G022082P05AtanP0 q11EdgeS004G022082P05AtanP1 q11EdgeS004G022082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7a893ae4a810c0e6 : q11EdgeS004G022082P05AtanP2 = N3.frac (498262795502214024907357589875827402390241) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanP2_exact : (q11EdgeS004G022082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G022082P05AtanP2 := by
  have hBridge1 : q11EdgeS004G022082P05AtanP2 = N3.frac (498262795502214024907357589875827402390241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a893ae4a810c0e6
  have hBridge2 : q11EdgeS004G022082P05AtanP1 = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_efb5e2c5bcb8dd5e
  have hBridge3 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge10 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (705877323266737351921 : Int) * (705877323266737351921 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (498262795502214024907357589875827402390241 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05AtanP1 * (q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (498262795502214024907357589875827402390241) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (498262795502214024907357589875827402390241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (498262795502214024907357589875827402390241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P05AtanP1 * (q11EdgeS004G022082P05AtanDown ^ 2)) = q11EdgeS004G022082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05AtanDown ^ 2) 1 q11EdgeS004G022082P05AtanP1 q11EdgeS004G022082P05AtanP2 q11EdgeS004G022082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5fb13324b6b0bc89 : q11EdgeS004G022082P05AtanP3 = N3.frac (351712408372504575107676216841656650082166078927263990193002961) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanP3_exact : (q11EdgeS004G022082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G022082P05AtanP3 := by
  have hBridge1 : q11EdgeS004G022082P05AtanP3 = N3.frac (351712408372504575107676216841656650082166078927263990193002961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5fb13324b6b0bc89
  have hBridge2 : q11EdgeS004G022082P05AtanP2 = N3.frac (498262795502214024907357589875827402390241) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7a893ae4a810c0e6
  have hBridge3 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge10 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (498262795502214024907357589875827402390241 : Int) * (705877323266737351921 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (351712408372504575107676216841656650082166078927263990193002961 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05AtanP2 * (q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (351712408372504575107676216841656650082166078927263990193002961) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351712408372504575107676216841656650082166078927263990193002961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (351712408372504575107676216841656650082166078927263990193002961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P05AtanP2 * (q11EdgeS004G022082P05AtanDown ^ 2)) = q11EdgeS004G022082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05AtanDown ^ 2) 2 q11EdgeS004G022082P05AtanP2 q11EdgeS004G022082P05AtanP3 q11EdgeS004G022082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eb35a477ce4b309f : q11EdgeS004G022082P05AtanP4 = N3.frac (248265813381681152729298144405634918565361998840200504072525460555535126520052038081) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanP4_exact : (q11EdgeS004G022082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G022082P05AtanP4 := by
  have hBridge1 : q11EdgeS004G022082P05AtanP4 = N3.frac (248265813381681152729298144405634918565361998840200504072525460555535126520052038081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eb35a477ce4b309f
  have hBridge2 : q11EdgeS004G022082P05AtanP3 = N3.frac (351712408372504575107676216841656650082166078927263990193002961) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5fb13324b6b0bc89
  have hBridge3 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge10 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351712408372504575107676216841656650082166078927263990193002961 : Int) * (705877323266737351921 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (248265813381681152729298144405634918565361998840200504072525460555535126520052038081 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05AtanP3 * (q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (248265813381681152729298144405634918565361998840200504072525460555535126520052038081) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (248265813381681152729298144405634918565361998840200504072525460555535126520052038081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (248265813381681152729298144405634918565361998840200504072525460555535126520052038081 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P05AtanP3 * (q11EdgeS004G022082P05AtanDown ^ 2)) = q11EdgeS004G022082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05AtanDown ^ 2) 3 q11EdgeS004G022082P05AtanP3 q11EdgeS004G022082P05AtanP4 q11EdgeS004G022082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ea368a592dc35d9 : q11EdgeS004G022082P05AtanP5 = N3.frac (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanP5_exact : (q11EdgeS004G022082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G022082P05AtanP5 := by
  have hBridge1 : q11EdgeS004G022082P05AtanP5 = N3.frac (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ea368a592dc35d9
  have hBridge2 : q11EdgeS004G022082P05AtanP4 = N3.frac (248265813381681152729298144405634918565361998840200504072525460555535126520052038081) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_eb35a477ce4b309f
  have hBridge3 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge10 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (248265813381681152729298144405634918565361998840200504072525460555535126520052038081 : Int) * (705877323266737351921 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05AtanP4 * (q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P05AtanP4 * (q11EdgeS004G022082P05AtanDown ^ 2)) = q11EdgeS004G022082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05AtanDown ^ 2) 4 q11EdgeS004G022082P05AtanP4 q11EdgeS004G022082P05AtanP5 q11EdgeS004G022082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8317168bf0871d3b : q11EdgeS004G022082P05AtanP6 = N3.frac (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanP6_exact : (q11EdgeS004G022082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G022082P05AtanP6 := by
  have hBridge1 : q11EdgeS004G022082P05AtanP6 = N3.frac (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8317168bf0871d3b
  have hBridge2 : q11EdgeS004G022082P05AtanP5 = N3.frac (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0ea368a592dc35d9
  have hBridge3 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-26568351911 : Int) * (-26568351911 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (705877323266737351921 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G022082P05AtanDown ^ 2) = (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanDown) := pow_two q11EdgeS004G022082P05AtanDown
  have hBridge10 : (q11EdgeS004G022082P05AtanDown ^ 2) = N3.frac (705877323266737351921) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (175245207808500434962053914572084751223898846916064976523363425643278045419875015668366717707844990503601 : Int) * (705877323266737351921 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G022082P05AtanP5 * (q11EdgeS004G022082P05AtanDown ^ 2)) = N3.frac (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G022082P05AtanP5 * (q11EdgeS004G022082P05AtanDown ^ 2)) = q11EdgeS004G022082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G022082P05AtanDown ^ 2) 5 q11EdgeS004G022082P05AtanP5 q11EdgeS004G022082P05AtanP6 q11EdgeS004G022082P05AtanP5_exact hBridge19
def q11EdgeS004G022082P05AtanSeries : QI := ⟨((-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599 : Rat) / (45045 * 2 ^ 507)), ((-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G022082P05AtanShifted : QI := ⟨((1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G022082P05AtanPositive : QI := ⟨((1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177 : Rat) / (4295825958251953125 * 2 ^ 507)), ((1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G022082P05AtanValue : QI := ⟨((268166817105 : Rat) / 274877906944), ((536333634211 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9f877dabded1f0c7 : q11EdgeS004G022082P05AtanSeries.lo = N3.frac (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0e78b890698299b : q11EdgeS004G022082P05AtanSeries.hi = N3.frac (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanSeries_exact : atser q11EdgeS004G022082P05AtanRatio = q11EdgeS004G022082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G022082P05AtanRatio q11EdgeS004G022082P05AtanDown q11EdgeS004G022082P05AtanUp q11EdgeS004G022082P05AtanH0 q11EdgeS004G022082P05AtanP6 q11EdgeS004G022082P05AtanSeries
    q11EdgeS004G022082P05AtanDown_exact q11EdgeS004G022082P05AtanUp_exact q11EdgeS004G022082P05AtanH0_exact q11EdgeS004G022082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P05AtanDown = N3.frac (-26568351911) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G022082P05AtanUp = N3.frac (-53136703821) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G022082P05AtanH0 = N3.frac (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1b39745420b22e15
  have hBridge7 : q11EdgeS004G022082P05AtanP6 = N3.frac (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8317168bf0871d3b
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-26568351911 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26568351910 rfl
  have hBridge11 : q11EdgeS004G022082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-26568351911 : Int) * (8730995890287360728496147030518368548656087684459326231230696477166962980600330279443460744223264082554397250065533261877 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-231968171346649346750086960114409672350289263713188505077290502630999848771699040907082834280237640498391781940231755513423856396947 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanH0) = N3.frac (-231968171346649346750086960114409672350289263713188505077290502630999848771699040907082834280237640498391781940231755513423856396947) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G022082P05AtanDown) = N3.frac (26568351911) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-26568351911) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (26568351911 : Int) * (123701618203187426343034981495568822015236532093745593517926151040601652790044958863783978740078840204163407434598922954767521 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3286548124382447044972145192157645550420528388569878570689822467756443560494149464604531460250157026428948496071297902203839433121082631 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G022082P05AtanDown) * q11EdgeS004G022082P05AtanP6) = N3.frac (3286548124382447044972145192157645550420528388569878570689822467756443560494149464604531460250157026428948496071297902203839433121082631) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3286548124382447044972145192157645550420528388569878570689822467756443560494149464604531460250157026428948496071297902203839433121082631 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3286548124382447044972145192157645550420528388569878570689822467756443560494149464604531460250157026428948496071297902203839433121082631 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G022082P05AtanDown) * q11EdgeS004G022082P05AtanP6) / (13 : Rat)) = N3.frac (3286548124382447044972145192157645550420528388569878570689822467756443560494149464604531460250157026428948496071297902203839433121082631) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-231968171346649346750086960114409672350289263713188505077290502630999848771699040907082834280237640498391781940231755513423856396947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3286548124382447044972145192157645550420528388569878570689822467756443560494149464604531460250157026428948496071297902203839433121082631 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanH0) - (((-q11EdgeS004G022082P05AtanDown) * q11EdgeS004G022082P05AtanP6) / (13 : Rat))) = N3.frac (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-231968171346649346750086960114409672350289263713188505077290502630999848771699040907082834280237640498391781940231755513423856396947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3286548124382447044972145192157645550420528388569878570689822467756443560494149464604531460250157026428948496071297902203839433121082631 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-911405012926703089062417026237798582321310901563294154445118699326298019239363098086304869680700785629507300542068078852724487507044717945566321062381128769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanH0) + (((-q11EdgeS004G022082P05AtanDown) * q11EdgeS004G022082P05AtanP6) / (13 : Rat))) = N3.frac (-911405012926703089062417026237798582321310901563294154445118699326298019239363098086304869680700785629507300542068078852724487507044717945566321062381128769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-53136703821 : Int) * 549755813888 - (-26568351911 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G022082P05AtanUp - q11EdgeS004G022082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-911405012926703089062417026237798582321310901563294154445118699326298019239363098086304869680700785629507300542068078852724487507044717945566321062381128769 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanH0) + (((-q11EdgeS004G022082P05AtanDown) * q11EdgeS004G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P05AtanUp - q11EdgeS004G022082P05AtanDown)) = N3.frac (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G022082P05AtanSeries.lo = N3.frac (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f877dabded1f0c7
  have hBridge53 : q11EdgeS004G022082P05AtanSeries.hi = N3.frac (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0e78b890698299b
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanH0) - (((-q11EdgeS004G022082P05AtanDown) * q11EdgeS004G022082P05AtanP6) / (13 : Rat))) = q11EdgeS004G022082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G022082P05AtanDown * q11EdgeS004G022082P05AtanH0) + (((-q11EdgeS004G022082P05AtanDown) * q11EdgeS004G022082P05AtanP6) / (13 : Rat))) + (q11EdgeS004G022082P05AtanUp - q11EdgeS004G022082P05AtanDown)) = q11EdgeS004G022082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_24f3e8b3bd05ce5b : q11EdgeS004G022082P05AtanShifted.lo = N3.frac (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f8db1673086fd83 : q11EdgeS004G022082P05AtanShifted.hi = N3.frac (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanShifted_exact : atanS q11EdgeS004G022082P05AtanReduced = q11EdgeS004G022082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G022082P05AtanReduced q11EdgeS004G022082P05AtanRatio q11EdgeS004G022082P05AtanIndex q11EdgeS004G022082P05AtanSeries q11EdgeS004G022082P05AtanShifted
    q11EdgeS004G022082P05AtanIndex_exact q11EdgeS004G022082P05AtanRatio_exact q11EdgeS004G022082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G022082P05AtanSeries.lo = N3.frac (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9f877dabded1f0c7
  have hBridge9 : q11EdgeS004G022082P05AtanSeries.hi = N3.frac (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0e78b890698299b
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-911405012926703111838195528208156603978277083215777818859380432115556514119832799638458743905156575338910320075656272005337565281139180218173592591483761599 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G022082P05AtanSeries.lo) = N3.frac (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-911405012909537663836710987411799553120134976729011243881600190355295733442692581731918109138913775325247657495083898663226958048020614666211640787524947009 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G022082P05AtanSeries.hi) = N3.frac (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G022082P05AtanShifted.lo = N3.frac (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24f3e8b3bd05ce5b
  have hBridge21 : q11EdgeS004G022082P05AtanShifted.hi = N3.frac (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f8db1673086fd83
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G022082P05AtanSeries.lo) = q11EdgeS004G022082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G022082P05AtanSeries.hi) = q11EdgeS004G022082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G022082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9915d971a76eff6f : q11EdgeS004G022082P05AtanPositive.lo = N3.frac (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bac7e6bb8b9f8877 : q11EdgeS004G022082P05AtanPositive.hi = N3.frac (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G022082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G022082P05AtanPositive_exact : atanP q11EdgeS004G022082P05AtanMagnitude = q11EdgeS004G022082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G022082P05AtanMagnitude q11EdgeS004G022082P05AtanReduced q11EdgeS004G022082P05AtanShifted q11EdgeS004G022082P05AtanPositive
    q11EdgeS004G022082P05AtanReduced_exact q11EdgeS004G022082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P05AtanMagnitude = N3.frac (3411271787958685413197) (2309872568475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt7 : (1 : Int) * 2309872568475000000000 < (3411271787958685413197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1101399219483685413196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G022082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G022082P05AtanShifted.lo = N3.frac (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_24f3e8b3bd05ce5b
  have hBridge24 : q11EdgeS004G022082P05AtanShifted.hi = N3.frac (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f8db1673086fd83
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1071335565976093392679348158627929297620582522415431844561513649106861840675690685408110519610836412816011708068263280151282620468668187345552445234786064146408303741948303 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P05AtanShifted.hi) = N3.frac (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (1071335565974456367988685953367868004037037852776497969185225724549781186348512550495137630744011212127151155666901683233630022694067787726737590012745809672354810290712177 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P05AtanShifted.lo) = N3.frac (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G022082P05AtanPositive.lo = N3.frac (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9915d971a76eff6f
  have hBridge46 : q11EdgeS004G022082P05AtanPositive.hi = N3.frac (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bac7e6bb8b9f8877
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G022082P05AtanShifted.hi) = q11EdgeS004G022082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G022082P05AtanShifted.lo) = q11EdgeS004G022082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G022082P05AtanValue_exact : atanI q11EdgeS004G022082P05AtanArgument = q11EdgeS004G022082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G022082P05AtanArgument q11EdgeS004G022082P05AtanMagnitude q11EdgeS004G022082P05AtanPositive q11EdgeS004G022082P05AtanValue
    q11EdgeS004G022082P05AtanMagnitude_exact q11EdgeS004G022082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P05AtanArgument = N3.frac (3411271787958685413197) (2309872568475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2309872568475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2309872568474999999999 rfl
  have hInt7 : (0 : Int) * 2309872568475000000000 ≤ (3411271787958685413197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3411271787958685413197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G022082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G022082P05AtanPositive.lo = N3.frac (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9915d971a76eff6f
  have hBridge10 : q11EdgeS004G022082P05AtanPositive.hi = N3.frac (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bac7e6bb8b9f8877
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1072667268420 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1478112969873766749948626253296043864460147150630380821959780258221091910346871137396052532978738943700415672862896216087291935657298298120572954981785897478395831204708352 rfl
  have hInt13 : (1755980471433635236467742738328296099953811131628992784086897279442041620528496528045088448614247492394764271667802771412466063059131140707072526930572205402356945248792177 : Int) * 1099511627776 < ((1072667268420 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 321812322273226786852449551069180791443156572074817584317989024931866425334874044790433078701197003063032699775359928915273876367963024268186609535590102521604168795291647 rfl
  have hBridge14 : (rdn q11EdgeS004G022082P05AtanPositive.lo) = N3.frac (1072667268420) 1099511627776 := root129_rdn_cert (1072667268420 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1072667268422 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1478115369961471325218038826069754259097078367236297676929011190180498178152092458806408755737287846867649459654106074202742824464277475269379058085429946286329696782123007 rfl
  have hInt17 : (1755980471435272261167404570049092361221361180289752782742701722612648266887063509373826129159481418994557252127564048063935902696922821050900211212738766488354236522615183 : Int) * 1099511627776 ≤ (1072667268422 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 321809922185522211583036978295470396806225355468900729348758092972460157529652723380076855942648099895798912984150070799822987560983847119380506431946053713670303217876992 rfl
  have hBridge18 : (rup q11EdgeS004G022082P05AtanPositive.hi) = N3.frac (1072667268422) 1099511627776 := root129_rup_cert (1072667268422 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G022082P05AtanValue.lo = N3.frac (268166817105) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G022082P05AtanValue.hi = N3.frac (536333634211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1072667268420 : Int) * 274877906944 = (268166817105 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G022082P05AtanPositive.lo) = q11EdgeS004G022082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1072667268422 : Int) * 549755813888 = (536333634211 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G022082P05AtanPositive.hi) = q11EdgeS004G022082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G022082P05 : EV := ⟨⟨((11968657803 : Rat) / 1099511627776), ((5984328903 : Rat) / 549755813888)⟩, ⟨((766752659059 : Rat) / 2199023255552), ((766752659061 : Rat) / 2199023255552)⟩, ⟨((268166817105 : Rat) / 274877906944), ((536333634211 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G022082P05AtU_exact : edge q11EdgeS004G022082P05U q11EdgeS004G022082Y = q11EdgeS004G022082P05 := by
  refine q11Edge082_exact q11EdgeS004G022082P05U q11EdgeS004G022082Y q11EdgeS004G022082P05LogArgument q11EdgeS004G022082P05AtanArgument q11EdgeS004G022082P05LogValue q11EdgeS004G022082P05AtanValue q11EdgeS004G022082P05
    q11EdgeS004G022082P05LogArgument_exact q11EdgeS004G022082P05AtanArgument_exact q11EdgeS004G022082P05LogValue_exact q11EdgeS004G022082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G022082P05U = N3.frac (3411271787958685413197) (2906972504917396202500) := rfl
  have hBridge5 : q11EdgeS004G022082Y = N3.frac (923949027390000000) (1162789001966958481) := rfl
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
  have hInt17 : 0 < (2906972504917396202500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2906972504917396202499 rfl
  have hInt18 : (0 : Int) * 2906972504917396202500 ≤ (3411271787958685413197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3411271787958685413197 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G022082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1162789001966958481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1162789001966958480 rfl
  have hInt22 : (0 : Int) * 1162789001966958481 ≤ (923949027390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923949027390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G022082P05LogValue.lo = N3.frac (766752659059) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G022082P05LogValue.hi = N3.frac (766752659061) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (766752659059 : Int) * (2199023255552 : Int) = (766752659059 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.lo) = N3.frac (766752659059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (766752659061 : Int) * (2199023255552 : Int) = (766752659061 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.hi) = N3.frac (766752659061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G022082P05AtanValue.lo = N3.frac (268166817105) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G022082P05AtanValue.hi = N3.frac (536333634211) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((766752659059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1432270596493 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1432270596493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3411271787958685413197 : Int) * (-1432270596493 : Int) * (6392500141563604926060591841280000 : Int) = (-4885864278539328971599805364118121 : Int) * 2906972504917396202500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4885864278539328971599805364118121) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2497070367798283174242418688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (923949027390000000 : Int) * (268166817105 : Int) * (2497070367798283174242418688 : Int) = (1935722420644037230515234375 : Int) * 1162789001966958481 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.lo) = N3.frac (1935722420644037230515234375) (2497070367798283174242418688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2497070367798283174242418688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4885864278539328971599805364118121 : Int) * 2497070367798283174242418688 + (1935722420644037230515234375 : Int) * 6392500141563604926060591841280000) * (6392500141563604926060591841280000 : Int) = (69585118309406338519194635881879 : Int) * 6392500141563604926060591841280000 * 2497070367798283174242418688 := rfl
  have hBridge57 : ((q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.lo)) = N3.frac (69585118309406338519194635881879) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((766752659061 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1432270596491 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1432270596491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2906972504917396202500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3411271787958685413197 : Int) * (-1432270596491 : Int) * (6392500141563604926060591841280000 : Int) = (-4885864278532506428023887993291727 : Int) * 2906972504917396202500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4885864278532506428023887993291727) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1162789001966958481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (923949027390000000 : Int) * (536333634211 : Int) * (4994140735596566348484837376 : Int) = (3871444841295292812806953125 : Int) * 1162789001966958481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.hi) = N3.frac (3871444841295292812806953125) (4994140735596566348484837376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4994140735596566348484837376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6392500141563604926060591841280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4885864278532506428023887993291727 : Int) * 4994140735596566348484837376 + (3871444841295292812806953125 : Int) * 6392500141563604926060591841280000) * (6392500141563604926060591841280000 : Int) = (69585118325468372369012006708273 : Int) * 6392500141563604926060591841280000 * 4994140735596566348484837376 := rfl
  have hBridge77 : ((q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.hi)) = N3.frac (69585118325468372369012006708273) (6392500141563604926060591841280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6392500141563604926060591841280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (11968657803 : Int) * 6392500141563604926060591841280000 ≤ (69585118309406338519194635881879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1357059758347442927118387043631104 rfl
  have hInt80 : (69585118309406338519194635881879 : Int) * 1099511627776 < ((11968657803 : Int)+1) * 6392500141563604926060591841280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5035440383216161998942204797648895 rfl
  have hBridge81 : (rdn ((q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.lo))) = N3.frac (11968657803) 1099511627776 := root129_rdn_cert (11968657803 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6392500141563604926060591841280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((11968657806 : Int)-1) * 6392500141563604926060591841280000 < (69585118325468372369012006708273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6232452458826142392646284605390847 rfl
  have hInt84 : (69585118325468372369012006708273 : Int) * 1099511627776 ≤ (11968657806 : Int) * 6392500141563604926060591841280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160047682737462533414307235889152 rfl
  have hBridge85 : (rup ((q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.hi))) = N3.frac (11968657806) 1099511627776 := root129_rup_cert (11968657806 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G022082P05.g.lo = N3.frac (11968657803) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (11968657803 : Int) * 1099511627776 = (11968657803 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.lo))) = q11EdgeS004G022082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G022082P05.g.hi = N3.frac (5984328903) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (11968657806 : Int) * 549755813888 = (5984328903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G022082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS004G022082Y * q11EdgeS004G022082P05AtanValue.hi))) = q11EdgeS004G022082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G022082P05.l.lo = N3.frac (766752659059) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (766752659059 : Int) * 2199023255552 = (766752659059 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.lo) = q11EdgeS004G022082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G022082P05.l.hi = N3.frac (766752659061) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (766752659061 : Int) * 2199023255552 = (766752659061 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G022082P05LogValue.hi) = q11EdgeS004G022082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G022082P05.a.lo = N3.frac (268166817105) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (268166817105 : Int) * 274877906944 = (268166817105 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G022082P05AtanValue.lo = q11EdgeS004G022082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G022082P05.a.hi = N3.frac (536333634211) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (536333634211 : Int) * 549755813888 = (536333634211 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G022082P05AtanValue.hi = q11EdgeS004G022082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G022082P05_exact : edge (q11EdgeS004G022082X - pinnedEdge 5) q11EdgeS004G022082Y = q11EdgeS004G022082P05 := by
  rw [q11EdgeS004G022082P05U_exact]
  exact q11EdgeS004G022082P05AtU_exact

end Li2Lean.P0.Q11Data
end
