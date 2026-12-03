/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G023.Coordinates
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
def q11EdgeS000G023082P01U : Rat := ((1269518336861586640303 : Rat) / 625203090514876922500)
def q11EdgeS000G023082P01LogArgument : Rat := ((1612342449483475265878327980364611103931809 : Rat) / 390878904389353386098479295323071006250000)
def q11EdgeS000G023082P01AtanArgument : Rat := ((1269518336861586640303 : Rat) / 25800035962500000000)
theorem q11EdgeS000G023082P01U_exact : q11EdgeS000G023082X - pinnedEdge 1 = q11EdgeS000G023082P01U := by
  have hBridge1 : q11EdgeS000G023082X = N3.frac (3007938991609330972481) (1250406181029753845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250406181029753845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007938991609330972481 : Int) * 32 - (12 : Int) * 1250406181029753845000) * (625203090514876922500 : Int) = (1269518336861586640303 : Int) * 1250406181029753845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G023082X - pinnedEdge 1) = N3.frac (1269518336861586640303) (625203090514876922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G023082P01U = N3.frac (1269518336861586640303) (625203090514876922500) := rfl
  have hInt9 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269518336861586640303 : Int) * 625203090514876922500 = (1269518336861586640303 : Int) * 625203090514876922500 := rfl
  have hBridge12 : (q11EdgeS000G023082X - pinnedEdge 1) = q11EdgeS000G023082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G023082P01LogArgument_exact : q11EdgeS000G023082P01U ^ 2 + q11EdgeS000G023082Y ^ 2 = q11EdgeS000G023082P01LogArgument := by
  have hBridge1 : q11EdgeS000G023082P01U = N3.frac (1269518336861586640303) (625203090514876922500) := rfl
  have hInt2 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269518336861586640303 : Int) * (1269518336861586640303 : Int) * (390878904389353386098479295323071006250000 : Int) = (1611676807627808972576921730364611103931809 : Int) * 625203090514876922500 * 625203090514876922500 := rfl
  have hBridge6 : (q11EdgeS000G023082P01U * q11EdgeS000G023082P01U) = N3.frac (1611676807627808972576921730364611103931809) (390878904389353386098479295323071006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01U ^ 2) = (q11EdgeS000G023082P01U * q11EdgeS000G023082P01U) := pow_two q11EdgeS000G023082P01U
  have hBridge8 : (q11EdgeS000G023082P01U ^ 2) = N3.frac (1611676807627808972576921730364611103931809) (390878904389353386098479295323071006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt10 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10320014385000000 : Int) * (10320014385000000 : Int) * (62540624702296541775756687251691361 : Int) = (106502696906606928225000000000000 : Int) * 250081236205950769 * 250081236205950769 := rfl
  have hBridge14 : (q11EdgeS000G023082Y * q11EdgeS000G023082Y) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G023082Y ^ 2) = (q11EdgeS000G023082Y * q11EdgeS000G023082Y) := pow_two q11EdgeS000G023082Y
  have hBridge16 : (q11EdgeS000G023082Y ^ 2) = N3.frac (106502696906606928225000000000000) (62540624702296541775756687251691361) := hBridge15.trans hBridge14
  have hInt17 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62540624702296541775756687251691361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611676807627808972576921730364611103931809 : Int) * 62540624702296541775756687251691361 + (106502696906606928225000000000000 : Int) * 390878904389353386098479295323071006250000) * (390878904389353386098479295323071006250000 : Int) = (1612342449483475265878327980364611103931809 : Int) * 390878904389353386098479295323071006250000 * 62540624702296541775756687251691361 := rfl
  have hBridge21 : ((q11EdgeS000G023082P01U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = N3.frac (1612342449483475265878327980364611103931809) (390878904389353386098479295323071006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G023082P01LogArgument = N3.frac (1612342449483475265878327980364611103931809) (390878904389353386098479295323071006250000) := rfl
  have hInt23 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612342449483475265878327980364611103931809 : Int) * 390878904389353386098479295323071006250000 = (1612342449483475265878327980364611103931809 : Int) * 390878904389353386098479295323071006250000 := rfl
  have hBridge26 : ((q11EdgeS000G023082P01U ^ 2) + (q11EdgeS000G023082Y ^ 2)) = q11EdgeS000G023082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G023082P01AtanArgument_exact : q11EdgeS000G023082P01U / q11EdgeS000G023082Y = q11EdgeS000G023082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G023082P01U = N3.frac (1269518336861586640303) (625203090514876922500) := rfl
  have hBridge2 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
  have hInt3 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (10320014385000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269518336861586640303 : Int) * 250081236205950769 * (25800035962500000000 : Int) = (1269518336861586640303 : Int) * 625203090514876922500 * (10320014385000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G023082P01U / q11EdgeS000G023082Y) = N3.frac (1269518336861586640303) (25800035962500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G023082P01AtanArgument = N3.frac (1269518336861586640303) (25800035962500000000) := rfl
  have hInt10 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269518336861586640303 : Int) * 25800035962500000000 = (1269518336861586640303 : Int) * 25800035962500000000 := rfl
  have hBridge13 : (q11EdgeS000G023082P01U / q11EdgeS000G023082Y) = q11EdgeS000G023082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G023082P01LogK : Int := 2
def q11EdgeS000G023082P01LogDown : Rat := ((141731017207 : Rat) / 137438953472)
def q11EdgeS000G023082P01LogUp : Rat := ((1133848137657 : Rat) / 1099511627776)
def q11EdgeS000G023082P01LogY : Rat := ((4292063735 : Rat) / 279169970679)
theorem q11EdgeS000G023082P01LogK_exact : logRed q11EdgeS000G023082P01LogArgument = q11EdgeS000G023082P01LogK := by
  have hBridge1 : q11EdgeS000G023082P01LogArgument = N3.frac (1612342449483475265878327980364611103931809) (390878904389353386098479295323071006250000) := rfl
  have hInt2 : (390878904389353386098479295323071006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (160821739759282418267788758328122128891089 : Int) * 1612342449483475265878327980364611103931809 + (-663376086306739369800773857868996994851847 : Int) * 390878904389353386098479295323071006250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G023082P01LogArgument.num = (1612342449483475265878327980364611103931809 : Int) ∧ q11EdgeS000G023082P01LogArgument.den = (390878904389353386098479295323071006250000 : Nat) := N3.canonical hInt2 (160821739759282418267788758328122128891089) (-663376086306739369800773857868996994851847) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612342449483475265878327980364611103931809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612342449483475265878327980364611103931809 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612342449483475265878327980364611103931809 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390878904389353386098479295323071006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390878904389353386098479295323071006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390878904389353386098479295323071006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612342449483475265878327980364611103931809 : Int) * 1 * (1563515617557413544393917181292284025000000 : Int) = (1612342449483475265878327980364611103931809 : Int) * 390878904389353386098479295323071006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G023082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612342449483475265878327980364611103931809) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612342449483475265878327980364611103931809 : Int) * 3 ≤ (4 : Int) * 1563515617557413544393917181292284025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1417035121779228379940684784075302788204573 rfl
  have hBridge42 : (q11EdgeS000G023082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1563515617557413544393917181292284025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563515617557413544393917181292284024999999 rfl
  have hInt45 : (2 : Int) * 1563515617557413544393917181292284025000000 ≤ (1612342449483475265878327980364611103931809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1709996113335598708847149578509265261795427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G023082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G023082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G023082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612342449483475265878327980364611103931809 : Int) - (Nat.log2 390878904389353386098479295323071006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G023082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G023082P01LogDown_exact : rdn (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK) = q11EdgeS000G023082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogArgument = N3.frac (1612342449483475265878327980364611103931809) (390878904389353386098479295323071006250000) := rfl
  have hInt10 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612342449483475265878327980364611103931809 : Int) * 1 * (1563515617557413544393917181292284025000000 : Int) = (1612342449483475265878327980364611103931809 : Int) * 390878904389353386098479295323071006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK) = N3.frac (1612342449483475265878327980364611103931809) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563515617557413544393917181292284025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1133848137656 : Int) * 1563515617557413544393917181292284025000000 ≤ (1612342449483475265878327980364611103931809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374857032041712788942955720417881894326784 rfl
  have hInt18 : (1612342449483475265878327980364611103931809 : Int) * 1099511627776 < ((1133848137656 : Int)+1) * 1563515617557413544393917181292284025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188658585515700755450961460874402130673215 rfl
  have hBridge19 : (rdn (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK)) = N3.frac (1133848137656) 1099511627776 := root129_rdn_cert (1133848137656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P01LogDown = N3.frac (141731017207) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133848137656 : Int) * 137438953472 = (141731017207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK)) = q11EdgeS000G023082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P01LogUp_exact : rup (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK) = q11EdgeS000G023082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G023082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G023082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G023082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogArgument = N3.frac (1612342449483475265878327980364611103931809) (390878904389353386098479295323071006250000) := rfl
  have hInt10 : (390878904389353386098479295323071006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1563515617557413544393917181292284025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612342449483475265878327980364611103931809 : Int) * 1 * (1563515617557413544393917181292284025000000 : Int) = (1612342449483475265878327980364611103931809 : Int) * 390878904389353386098479295323071006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK) = N3.frac (1612342449483475265878327980364611103931809) (1563515617557413544393917181292284025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1563515617557413544393917181292284025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1133848137657 : Int)-1) * 1563515617557413544393917181292284025000000 < (1612342449483475265878327980364611103931809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 374857032041712788942955720417881894326783 rfl
  have hInt18 : (1612342449483475265878327980364611103931809 : Int) * 1099511627776 ≤ (1133848137657 : Int) * 1563515617557413544393917181292284025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1188658585515700755450961460874402130673216 rfl
  have hBridge19 : (rup (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK)) = N3.frac (1133848137657) 1099511627776 := root129_rup_cert (1133848137657 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G023082P01LogUp = N3.frac (1133848137657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1133848137657 : Int) * 1099511627776 = (1133848137657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G023082P01LogArgument / pow2z q11EdgeS000G023082P01LogK)) = q11EdgeS000G023082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G023082P01LogY_exact : logCoordinate q11EdgeS000G023082P01LogDown = q11EdgeS000G023082P01LogY := by
  have hBridge1 : q11EdgeS000G023082P01LogDown = N3.frac (141731017207) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((141731017207 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (4292063735 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS000G023082P01LogDown - (1 : Rat)) = N3.frac (4292063735) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((141731017207 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (279169970679 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS000G023082P01LogDown + (1 : Rat)) = N3.frac (279169970679) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4292063735 : Int) * 137438953472 * (279169970679 : Int) = (4292063735 : Int) * 137438953472 * (279169970679 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G023082P01LogDown - (1 : Rat)) / (q11EdgeS000G023082P01LogDown + (1 : Rat))) = N3.frac (4292063735) (279169970679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G023082P01LogDown = ((q11EdgeS000G023082P01LogDown - (1 : Rat)) / (q11EdgeS000G023082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G023082P01LogDown = N3.frac (4292063735) (279169970679) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt23 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4292063735 : Int) * 279169970679 = (4292063735 : Int) * 279169970679 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G023082P01LogDown = q11EdgeS000G023082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G023082P01LogH0 : Rat := ((221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252 : Rat) / 221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477)
def q11EdgeS000G023082P01LogH1 : Rat := ((947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839 : Rat) / 2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597)
def q11EdgeS000G023082P01LogH2 : Rat := ((36456608377622635610480896521488564892333319313104650162864640515677792 : Rat) / 182252265356636836694142706732221935911924813181528611900557438487689585)
def q11EdgeS000G023082P01LogH3 : Rat := ((66826288252371196618003004704780526124557168791 : Rat) / 467698017466917791261059434748197473700075523437)
def q11EdgeS000G023082P01LogH4 : Rat := ((95273377124222070698164 : Rat) / 857294597818050916931451)
def q11EdgeS000G023082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P01LogP1 : Rat := ((18421811105302150225 : Rat) / 77935872528913719721041)
def q11EdgeS000G023082P01LogP2 : Rat := ((339363124399433629765657792008467550625 : Rat) / 6074000226843088198195577074651915242858123681)
def q11EdgeS000G023082P01LogP3 : Rat := ((6251683373791521540921445121557627977264136362951542640625 : Rat) / 473382507419835939465305731772005028342661852419554836105343996071921)
def q11EdgeS000G023082P01LogP4 : Rat := ((115167330202145465015413257009640147319826944413051692480443139413586937890625 : Rat) / 36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761)
def q11EdgeS000G023082P01LogP5 : Rat := ((2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625 : Rat) / 2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201)
def q11EdgeS000G023082P01LogP6 : Rat := ((39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625 : Rat) / 224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241)
theorem q11EdgeS000G023082P01LogH6_exact : hsum (q11EdgeS000G023082P01LogY ^ 2) 6 0 = q11EdgeS000G023082P01LogH6 := by
  have hBridge1 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt2 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge6 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge8 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G023082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G023082P01LogH5_exact : hsum (q11EdgeS000G023082P01LogY ^ 2) 5 1 = q11EdgeS000G023082P01LogH5 := by
  have hBridge1 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt2 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge6 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge8 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18421811105302150225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 77935872528913719721041 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH6)) = q11EdgeS000G023082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 5 0 q11EdgeS000G023082P01LogH6 q11EdgeS000G023082P01LogH5 q11EdgeS000G023082P01LogH6_exact hBridge32
theorem q11EdgeS000G023082P01LogH4_exact : hsum (q11EdgeS000G023082P01LogY ^ 2) 4 2 = q11EdgeS000G023082P01LogH4 := by
  have hBridge1 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt2 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge6 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge8 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogH4 = N3.frac (95273377124222070698164) (857294597818050916931451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (857294597818050916931451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18421811105302150225 : Int) * (1 : Int) * (857294597818050916931451 : Int) = (18421811105302150225 : Int) * 77935872528913719721041 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH5) = N3.frac (18421811105302150225) (857294597818050916931451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (857294597818050916931451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (857294597818050916931451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 857294597818050916931451 + (18421811105302150225 : Int) * 9) * (857294597818050916931451 : Int) = (95273377124222070698164 : Int) * 9 * 857294597818050916931451 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH5)) = N3.frac (95273377124222070698164) (857294597818050916931451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (857294597818050916931451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (857294597818050916931451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95273377124222070698164 : Int) * 857294597818050916931451 = (95273377124222070698164 : Int) * 857294597818050916931451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH5)) = q11EdgeS000G023082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 4 1 q11EdgeS000G023082P01LogH5 q11EdgeS000G023082P01LogH4 q11EdgeS000G023082P01LogH5_exact hBridge32
theorem q11EdgeS000G023082P01LogH3_exact : hsum (q11EdgeS000G023082P01LogY ^ 2) 3 3 = q11EdgeS000G023082P01LogH3 := by
  have hBridge1 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt2 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge6 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge8 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogH3 = N3.frac (66826288252371196618003004704780526124557168791) (467698017466917791261059434748197473700075523437) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P01LogH4 = N3.frac (95273377124222070698164) (857294597818050916931451) := rfl
  have hInt19 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (857294597818050916931451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66814002495273970180151347821171067671439360491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18421811105302150225 : Int) * (95273377124222070698164 : Int) * (66814002495273970180151347821171067671439360491 : Int) = (1755108156746633978808126229922636159686900 : Int) * 77935872528913719721041 * 857294597818050916931451 := rfl
  have hBridge23 : ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH4) = N3.frac (1755108156746633978808126229922636159686900) (66814002495273970180151347821171067671439360491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66814002495273970180151347821171067671439360491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467698017466917791261059434748197473700075523437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66814002495273970180151347821171067671439360491 + (1755108156746633978808126229922636159686900 : Int) * 7) * (467698017466917791261059434748197473700075523437 : Int) = (66826288252371196618003004704780526124557168791 : Int) * 7 * 66814002495273970180151347821171067671439360491 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH4)) = N3.frac (66826288252371196618003004704780526124557168791) (467698017466917791261059434748197473700075523437) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467698017466917791261059434748197473700075523437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467698017466917791261059434748197473700075523437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (66826288252371196618003004704780526124557168791 : Int) * 467698017466917791261059434748197473700075523437 = (66826288252371196618003004704780526124557168791 : Int) * 467698017466917791261059434748197473700075523437 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH4)) = q11EdgeS000G023082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 3 2 q11EdgeS000G023082P01LogH4 q11EdgeS000G023082P01LogH3 q11EdgeS000G023082P01LogH4_exact hBridge32
theorem q11EdgeS000G023082P01LogH2_exact : hsum (q11EdgeS000G023082P01LogY ^ 2) 2 4 = q11EdgeS000G023082P01LogH2 := by
  have hBridge1 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt2 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge6 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge8 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogH2 = N3.frac (36456608377622635610480896521488564892333319313104650162864640515677792) (182252265356636836694142706732221935911924813181528611900557438487689585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P01LogH3 = N3.frac (66826288252371196618003004704780526124557168791) (467698017466917791261059434748197473700075523437) := rfl
  have hInt19 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467698017466917791261059434748197473700075523437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36450453071327367338828541346444387182384962636305722380111487697537917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18421811105302150225 : Int) * (66826288252371196618003004704780526124557168791 : Int) * (36450453071327367338828541346444387182384962636305722380111487697537917 : Int) = (1231061259053654330471035008835541989671335359785556550630563627975 : Int) * 77935872528913719721041 * 467698017466917791261059434748197473700075523437 := rfl
  have hBridge23 : ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH3) = N3.frac (1231061259053654330471035008835541989671335359785556550630563627975) (36450453071327367338828541346444387182384962636305722380111487697537917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36450453071327367338828541346444387182384962636305722380111487697537917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (182252265356636836694142706732221935911924813181528611900557438487689585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36450453071327367338828541346444387182384962636305722380111487697537917 + (1231061259053654330471035008835541989671335359785556550630563627975 : Int) * 5) * (182252265356636836694142706732221935911924813181528611900557438487689585 : Int) = (36456608377622635610480896521488564892333319313104650162864640515677792 : Int) * 5 * 36450453071327367338828541346444387182384962636305722380111487697537917 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH3)) = N3.frac (36456608377622635610480896521488564892333319313104650162864640515677792) (182252265356636836694142706732221935911924813181528611900557438487689585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (182252265356636836694142706732221935911924813181528611900557438487689585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (182252265356636836694142706732221935911924813181528611900557438487689585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36456608377622635610480896521488564892333319313104650162864640515677792 : Int) * 182252265356636836694142706732221935911924813181528611900557438487689585 = (36456608377622635610480896521488564892333319313104650162864640515677792 : Int) * 182252265356636836694142706732221935911924813181528611900557438487689585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH3)) = q11EdgeS000G023082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 2 3 q11EdgeS000G023082P01LogH3 q11EdgeS000G023082P01LogH2 q11EdgeS000G023082P01LogH3_exact hBridge32
theorem q11EdgeS000G023082P01LogH1_exact : hsum (q11EdgeS000G023082P01LogY ^ 2) 1 5 = q11EdgeS000G023082P01LogH1 := by
  have hBridge1 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt2 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge6 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge8 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogH1 = N3.frac (947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839) (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P01LogH2 = N3.frac (36456608377622635610480896521488564892333319313104650162864640515677792) (182252265356636836694142706732221935911924813181528611900557438487689585) := rfl
  have hInt19 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (182252265356636836694142706732221935911924813181528611900557438487689585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18421811105302150225 : Int) * (36456608377622635610480896521488564892333319313104650162864640515677792 : Int) * (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) = (134319350614508014922512199648942746221253711660161565920570261751760382608767264176060640 : Int) * 77935872528913719721041 * 182252265356636836694142706732221935911924813181528611900557438487689585 := rfl
  have hBridge23 : ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH2) = N3.frac (134319350614508014922512199648942746221253711660161565920570261751760382608767264176060640) (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 + (134319350614508014922512199648942746221253711660161565920570261751760382608767264176060640 : Int) * 3) * (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) = (947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839 : Int) * 3 * 2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH2)) = N3.frac (947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839) (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839 : Int) * 2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 = (947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839 : Int) * 2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH2)) = q11EdgeS000G023082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 1 4 q11EdgeS000G023082P01LogH2 q11EdgeS000G023082P01LogH1 q11EdgeS000G023082P01LogH2_exact hBridge32
theorem q11EdgeS000G023082P01LogH0_exact : hsum (q11EdgeS000G023082P01LogY ^ 2) 0 6 = q11EdgeS000G023082P01LogH0 := by
  have hBridge1 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt2 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge6 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge8 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G023082P01LogH0 = N3.frac (221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252) (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G023082P01LogH1 = N3.frac (947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839) (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597) := rfl
  have hInt19 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18421811105302150225 : Int) * (947066940746654938177896874528012474350965798725218357666735283666986019670648108898762797839 : Int) * (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) = (17446688286511261420965332566292744464242585156359373429867055377694942720023912425973818581990945883683683363775 : Int) * 77935872528913719721041 * 2840797864188121290488923086985090594814233635040674588302444140215702777864118024903760211597 := rfl
  have hBridge23 : ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH1) = N3.frac (17446688286511261420965332566292744464242585156359373429867055377694942720023912425973818581990945883683683363775) (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 + (17446688286511261420965332566292744464242585156359373429867055377694942720023912425973818581990945883683683363775 : Int) * 1) * (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) = (221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252 : Int) * 1 * 221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH1)) = N3.frac (221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252) (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252 : Int) * 221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 = (221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252 : Int) * 221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G023082P01LogY ^ 2) * q11EdgeS000G023082P01LogH1)) = q11EdgeS000G023082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 0 5 q11EdgeS000G023082P01LogH1 q11EdgeS000G023082P01LogH0 q11EdgeS000G023082P01LogH1_exact hBridge32
theorem q11EdgeS000G023082P01LogP0_exact : (q11EdgeS000G023082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P01LogP0 := by
  have hBridge1 : q11EdgeS000G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G023082P01LogP1_exact : (q11EdgeS000G023082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P01LogP1 := by
  have hBridge1 : q11EdgeS000G023082P01LogP1 = N3.frac (18421811105302150225) (77935872528913719721041) := rfl
  have hBridge2 : q11EdgeS000G023082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt4 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge8 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge10 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18421811105302150225 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 1 * 77935872528913719721041 := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogP0 * (q11EdgeS000G023082P01LogY ^ 2)) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18421811105302150225 : Int) * 77935872528913719721041 = (18421811105302150225 : Int) * 77935872528913719721041 := rfl
  have hBridge19 : (q11EdgeS000G023082P01LogP0 * (q11EdgeS000G023082P01LogY ^ 2)) = q11EdgeS000G023082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 0 q11EdgeS000G023082P01LogP0 q11EdgeS000G023082P01LogP1 q11EdgeS000G023082P01LogP0_exact hBridge19
theorem q11EdgeS000G023082P01LogP2_exact : (q11EdgeS000G023082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P01LogP2 := by
  have hBridge1 : q11EdgeS000G023082P01LogP2 = N3.frac (339363124399433629765657792008467550625) (6074000226843088198195577074651915242858123681) := rfl
  have hBridge2 : q11EdgeS000G023082P01LogP1 = N3.frac (18421811105302150225) (77935872528913719721041) := rfl
  have hBridge3 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt4 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge8 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge10 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge9.trans hBridge8
  have hInt11 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6074000226843088198195577074651915242858123681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18421811105302150225 : Int) * (18421811105302150225 : Int) * (6074000226843088198195577074651915242858123681 : Int) = (339363124399433629765657792008467550625 : Int) * 77935872528913719721041 * 77935872528913719721041 := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogP1 * (q11EdgeS000G023082P01LogY ^ 2)) = N3.frac (339363124399433629765657792008467550625) (6074000226843088198195577074651915242858123681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6074000226843088198195577074651915242858123681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6074000226843088198195577074651915242858123681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (339363124399433629765657792008467550625 : Int) * 6074000226843088198195577074651915242858123681 = (339363124399433629765657792008467550625 : Int) * 6074000226843088198195577074651915242858123681 := rfl
  have hBridge19 : (q11EdgeS000G023082P01LogP1 * (q11EdgeS000G023082P01LogY ^ 2)) = q11EdgeS000G023082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 1 q11EdgeS000G023082P01LogP1 q11EdgeS000G023082P01LogP2 q11EdgeS000G023082P01LogP1_exact hBridge19
theorem q11EdgeS000G023082P01LogP3_exact : (q11EdgeS000G023082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P01LogP3 := by
  have hBridge1 : q11EdgeS000G023082P01LogP3 = N3.frac (6251683373791521540921445121557627977264136362951542640625) (473382507419835939465305731772005028342661852419554836105343996071921) := rfl
  have hBridge2 : q11EdgeS000G023082P01LogP2 = N3.frac (339363124399433629765657792008467550625) (6074000226843088198195577074651915242858123681) := rfl
  have hBridge3 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt4 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge8 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge10 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge9.trans hBridge8
  have hInt11 : (6074000226843088198195577074651915242858123681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473382507419835939465305731772005028342661852419554836105343996071921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (339363124399433629765657792008467550625 : Int) * (18421811105302150225 : Int) * (473382507419835939465305731772005028342661852419554836105343996071921 : Int) = (6251683373791521540921445121557627977264136362951542640625 : Int) * 6074000226843088198195577074651915242858123681 * 77935872528913719721041 := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogP2 * (q11EdgeS000G023082P01LogY ^ 2)) = N3.frac (6251683373791521540921445121557627977264136362951542640625) (473382507419835939465305731772005028342661852419554836105343996071921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473382507419835939465305731772005028342661852419554836105343996071921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473382507419835939465305731772005028342661852419554836105343996071921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6251683373791521540921445121557627977264136362951542640625 : Int) * 473382507419835939465305731772005028342661852419554836105343996071921 = (6251683373791521540921445121557627977264136362951542640625 : Int) * 473382507419835939465305731772005028342661852419554836105343996071921 := rfl
  have hBridge19 : (q11EdgeS000G023082P01LogP2 * (q11EdgeS000G023082P01LogY ^ 2)) = q11EdgeS000G023082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 2 q11EdgeS000G023082P01LogP2 q11EdgeS000G023082P01LogP3 q11EdgeS000G023082P01LogP2_exact hBridge19
theorem q11EdgeS000G023082P01LogP4_exact : (q11EdgeS000G023082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P01LogP4 := by
  have hBridge1 : q11EdgeS000G023082P01LogP4 = N3.frac (115167330202145465015413257009640147319826944413051692480443139413586937890625) (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761) := rfl
  have hBridge2 : q11EdgeS000G023082P01LogP3 = N3.frac (6251683373791521540921445121557627977264136362951542640625) (473382507419835939465305731772005028342661852419554836105343996071921) := rfl
  have hBridge3 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt4 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge8 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge10 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge9.trans hBridge8
  have hInt11 : (473382507419835939465305731772005028342661852419554836105343996071921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6251683373791521540921445121557627977264136362951542640625 : Int) * (18421811105302150225 : Int) * (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 : Int) = (115167330202145465015413257009640147319826944413051692480443139413586937890625 : Int) * 473382507419835939465305731772005028342661852419554836105343996071921 * 77935872528913719721041 := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogP3 * (q11EdgeS000G023082P01LogY ^ 2)) = N3.frac (115167330202145465015413257009640147319826944413051692480443139413586937890625) (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (115167330202145465015413257009640147319826944413051692480443139413586937890625 : Int) * 36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 = (115167330202145465015413257009640147319826944413051692480443139413586937890625 : Int) * 36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 := rfl
  have hBridge19 : (q11EdgeS000G023082P01LogP3 * (q11EdgeS000G023082P01LogY ^ 2)) = q11EdgeS000G023082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 3 q11EdgeS000G023082P01LogP3 q11EdgeS000G023082P01LogP4 q11EdgeS000G023082P01LogP3_exact hBridge19
theorem q11EdgeS000G023082P01LogP5_exact : (q11EdgeS000G023082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P01LogP5 := by
  have hBridge1 : q11EdgeS000G023082P01LogP5 = N3.frac (2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625) (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201) := rfl
  have hBridge2 : q11EdgeS000G023082P01LogP4 = N3.frac (115167330202145465015413257009640147319826944413051692480443139413586937890625) (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761) := rfl
  have hBridge3 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt4 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge8 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge10 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge9.trans hBridge8
  have hInt11 : (36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (115167330202145465015413257009640147319826944413051692480443139413586937890625 : Int) * (18421811105302150225 : Int) * (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 : Int) = (2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625 : Int) * 36893478755689886889466533597208968763821216039489280367564209613190945167066467855892989761 * 77935872528913719721041 := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogP4 * (q11EdgeS000G023082P01LogY ^ 2)) = N3.frac (2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625) (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625 : Int) * 2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 = (2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625 : Int) * 2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 := rfl
  have hBridge19 : (q11EdgeS000G023082P01LogP4 * (q11EdgeS000G023082P01LogY ^ 2)) = q11EdgeS000G023082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 4 q11EdgeS000G023082P01LogP4 q11EdgeS000G023082P01LogP5 q11EdgeS000G023082P01LogP4_exact hBridge19
theorem q11EdgeS000G023082P01LogP6_exact : (q11EdgeS000G023082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P01LogP6 := by
  have hBridge1 : q11EdgeS000G023082P01LogP6 = N3.frac (39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625) (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241) := rfl
  have hBridge2 : q11EdgeS000G023082P01LogP5 = N3.frac (2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625) (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201) := rfl
  have hBridge3 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hInt4 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge8 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge10 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge9.trans hBridge8
  have hInt11 : (2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2121590802485883056979556481881544702023669588948292233690738482789875742989982561731338369140625 : Int) * (18421811105302150225 : Int) * (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 : Int) = (39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625 : Int) * 2875325457451633378433083211594255690435251064630647573081736766366282297416750383452004623771696921800368389261201 * 77935872528913719721041 := rfl
  have hBridge15 : (q11EdgeS000G023082P01LogP5 * (q11EdgeS000G023082P01LogY ^ 2)) = N3.frac (39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625) (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625 : Int) * 224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 = (39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625 : Int) * 224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 := rfl
  have hBridge19 : (q11EdgeS000G023082P01LogP5 * (q11EdgeS000G023082P01LogY ^ 2)) = q11EdgeS000G023082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01LogY ^ 2) 5 q11EdgeS000G023082P01LogP5 q11EdgeS000G023082P01LogP6 q11EdgeS000G023082P01LogP5_exact hBridge19
def q11EdgeS000G023082P01LogPositive : QI := ⟨((194757255157 : Rat) / 137438953472), ((779029020629 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082P01LogPositive_exact : logPos q11EdgeS000G023082P01LogArgument q11EdgeS000G023082P01LogK = q11EdgeS000G023082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G023082P01LogArgument q11EdgeS000G023082P01LogK q11EdgeS000G023082P01LogDown q11EdgeS000G023082P01LogUp q11EdgeS000G023082P01LogY q11EdgeS000G023082P01LogH0 q11EdgeS000G023082P01LogP6 q11EdgeS000G023082P01LogPositive
    q11EdgeS000G023082P01LogDown_exact q11EdgeS000G023082P01LogUp_exact q11EdgeS000G023082P01LogY_exact q11EdgeS000G023082P01LogH0_exact q11EdgeS000G023082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P01LogDown = N3.frac (141731017207) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G023082P01LogUp = N3.frac (1133848137657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G023082P01LogY = N3.frac (4292063735) (279169970679) := rfl
  have hBridge7 : q11EdgeS000G023082P01LogH0 = N3.frac (221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252) (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477) := rfl
  have hBridge8 : q11EdgeS000G023082P01LogP6 = N3.frac (39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625) (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (141731017207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141731017206 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G023082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (279169970679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279169970678 rfl
  have hInt15 : (0 : Int) * 279169970679 ≤ (4292063735 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4292063735 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G023082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4292063735 : Int) * (221417506912062281400768372625323980907978574561716222500723598065581431843809803438230329849002653924512049656476252 : Int) * (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 : Int) = (950338051711374352061602933280119801080967212033335717956546766515998215306190241574706711321992316828153595901080929097921220 : Int) * 279169970679 * 221400060223775770139347407292757688163514331976559863127293731010203736901089779525804356030420662978628365973112477 := rfl
  have hBridge21 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0) = N3.frac (950338051711374352061602933280119801080967212033335717956546766515998215306190241574706711321992316828153595901080929097921220) (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (950338051711374352061602933280119801080967212033335717956546766515998215306190241574706711321992316828153595901080929097921220 : Int) * (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 : Int) = (1900676103422748704123205866560239602161934424066671435913093533031996430612380483149413422643984633656307191802161858195842440 : Int) * 1 * 61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) = N3.frac (1900676103422748704123205866560239602161934424066671435913093533031996430612380483149413422643984633656307191802161858195842440) (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (62559477433518520299519990164223652699859153264476274058422941118283857353174359982638938089115413672985217588695130615673254978547970196070406703639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4292063735 : Int) * (39083545006141341243126381480890232297694269561602444863015685329684793556774106242925182598920555209427597900390625 : Int) * (62559477433518520299519990164223652699859153264476274058422941118283857353174359982638938089115413672985217588695130615673254978547970196070406703639 : Int) = (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375 : Int) * 279169970679 * 224090998331091028281835549722118444324583799497072963112437914310548923067590834428734442719626065319128412117560276228312907077804630241 := rfl
  have hBridge31 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) = N3.frac (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375) (62559477433518520299519990164223652699859153264476274058422941118283857353174359982638938089115413672985217588695130615673254978547970196070406703639) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (279169970679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4292063735 : Int) * (4292063735 : Int) * (77935872528913719721041 : Int) = (18421811105302150225 : Int) * 279169970679 * 279169970679 := rfl
  have hBridge36 : (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) = N3.frac (18421811105302150225) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G023082P01LogY ^ 2) = (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogY) := pow_two q11EdgeS000G023082P01LogY
  have hBridge38 : (q11EdgeS000G023082P01LogY ^ 2) = N3.frac (18421811105302150225) (77935872528913719721041) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 77935872528913719721041 - (18421811105302150225 : Int) * 1) * (77935872528913719721041 : Int) = (77917450717808417570816 : Int) * 1 * 77935872528913719721041 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2)) = N3.frac (77917450717808417570816) (77935872528913719721041) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (62559477433518520299519990164223652699859153264476274058422941118283857353174359982638938089115413672985217588695130615673254978547970196070406703639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (77935872528913719721041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62544690162410480343665228024323856005377352362737577798168535535536638668799538751380610982068710662539054573074662410578140684803010536262403620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (77917450717808417570816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375 : Int) * 77935872528913719721041 * (62544690162410480343665228024323856005377352362737577798168535535536638668799538751380610982068710662539054573074662410578140684803010536262403620864 : Int) = (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375 : Int) * 62559477433518520299519990164223652699859153264476274058422941118283857353174359982638938089115413672985217588695130615673254978547970196070406703639 * (77917450717808417570816 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))) = N3.frac (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375) (62544690162410480343665228024323856005377352362737577798168535535536638668799538751380610982068710662539054573074662410578140684803010536262403620864) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (62544690162410480343665228024323856005377352362737577798168535535536638668799538751380610982068710662539054573074662410578140684803010536262403620864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375 : Int) * (31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 : Int) = (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375 : Int) * 1 * 62544690162410480343665228024323856005377352362737577798168535535536638668799538751380610982068710662539054573074662410578140684803010536262403620864 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2)))) = N3.frac (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375) (31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G023082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G023082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G023082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G023082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133848137657 : Int) * 137438953472 - (141731017207 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS000G023082P01LogUp - q11EdgeS000G023082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1133848137656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (141731017207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1133848137656 : Int) = (1 : Int) * 1099511627776 * (141731017207 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G023082P01LogUp - q11EdgeS000G023082P01LogDown) / q11EdgeS000G023082P01LogDown) = N3.frac (1) (1133848137656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (802656857084267831077037092978822818735676021988465581743162872706053529582927413976051174269881786835917867021124834269086138788305301882034179801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1900676103422748704123205866560239602161934424066671435913093533031996430612380483149413422643984633656307191802161858195842440 : Int) * 31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 - (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375 : Int) * 61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883) * (802656857084267831077037092978822818735676021988465581743162872706053529582927413976051174269881786835917867021124834269086138788305301882034179801088 : Int) = (24682639436493026188101118889677600364019317228545839052746202375551710043350112248160266174351203168626825982067335036938460150851045176529236606215 : Int) * 61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 * 31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) = N3.frac (24682639436493026188101118889677600364019317228545839052746202375551710043350112248160266174351203168626825982067335036938460150851045176529236606215) (802656857084267831077037092978822818735676021988465581743162872706053529582927413976051174269881786835917867021124834269086138788305301882034179801088) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G023082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (802656857084267831077037092978822818735676021988465581743162872706053529582927413976051174269881786835917867021124834269086138788305301882034179801088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (382736614744314113176840349664126786582792292589409628745633541443850292960609156597161852965298551004370625982820908674758023637917185727135744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((24682639436493026188101118889677600364019317228545839052746202375551710043350112248160266174351203168626825982067335036938460150851045176529236606215 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 802656857084267831077037092978822818735676021988465581743162872706053529582927413976051174269881786835917867021124834269086138788305301882034179801088) * (382736614744314113176840349664126786582792292589409628745633541443850292960609156597161852965298551004370625982820908674758023637917185727135744000000000000000000000 : Int) = (542355210460008358731786997140730533695133018602909130962090479334741658175225731828260274741653772418371344968979086187740377191366427029122085971109227537088424371 : Int) * 802656857084267831077037092978822818735676021988465581743162872706053529582927413976051174269881786835917867021124834269086138788305301882034179801088 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) + ((q11EdgeS000G023082P01LogK : Rat) * L2.lo)) = N3.frac (542355210460008358731786997140730533695133018602909130962090479334741658175225731828260274741653772418371344968979086187740377191366427029122085971109227537088424371) (382736614744314113176840349664126786582792292589409628745633541443850292960609156597161852965298551004370625982820908674758023637917185727135744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1900676103422748704123205866560239602161934424066671435913093533031996430612380483149413422643984633656307191802161858195842440 : Int) * 31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 + (167749066156099603033882559975904561560659298502668202083886665739711621405991804992296276551079965160449523056428743896484375 : Int) * 61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883) * (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 : Int) = (74047918309479078564329190025220840430925169599873806460718948658624541033171255291004714112750132243849291572790871425450089679103825556147768412395 : Int) * 61808248321000315928472259438113834573660121415492489104534844130739090280493464073365376596903013315779421732351491506459061883 * 31272345081205240171832614012161928002688676181368788899084267767768319334399769375690305491034355331269527286537331205289070342401505268131201810432 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) = N3.frac (74047918309479078564329190025220840430925169599873806460718948658624541033171255291004714112750132243849291572790871425450089679103825556147768412395) (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1133848137656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((74047918309479078564329190025220840430925169599873806460718948658624541033171255291004714112750132243849291572790871425450089679103825556147768412395 : Int) * 1133848137656 + (1 : Int) * 2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264) * (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 : Int) = (74047918311602793805623136160568490267164579643226001056710384406125448879843110819512801272244974140988669309391872522172020248680333104550369839339 : Int) * 2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 * 1133848137656 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) + ((q11EdgeS000G023082P01LogUp - q11EdgeS000G023082P01LogDown) / q11EdgeS000G023082P01LogDown)) = N3.frac (74047918311602793805623136160568490267164579643226001056710384406125448879843110819512801272244974140988669309391872522172020248680333104550369839339) (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G023082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1148209844232942339530521048992380359748376877768228886236900624331550878881827469791485558895895653013111877948462726024274070913751557181407232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((74047918311602793805623136160568490267164579643226001056710384406125448879843110819512801272244974140988669309391872522172020248680333104550369839339 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264) * (1148209844232942339530521048992380359748376877768228886236900624331550878881827469791485558895895653013111877948462726024274070913751557181407232000000000000000000000 : Int) = (1627065631381037742538160998590981129055507493592665524605329395372790110596048704708369922166688444863873198958379003430723414192743016296152829822957424189983556327 : Int) * 2407970571252803493231111278936468456207028065965396745229488618118160588748782241928153522809645360507753601063374502807258416364915905646102539403264 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) + ((q11EdgeS000G023082P01LogUp - q11EdgeS000G023082P01LogDown) / q11EdgeS000G023082P01LogDown)) + ((q11EdgeS000G023082P01LogK : Rat) * L2.hi)) = N3.frac (1627065631381037742538160998590981129055507493592665524605329395372790110596048704708369922166688444863873198958379003430723414192743016296152829822957424189983556327) (1148209844232942339530521048992380359748376877768228886236900624331550878881827469791485558895895653013111877948462726024274070913751557181407232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (382736614744314113176840349664126786582792292589409628745633541443850292960609156597161852965298551004370625982820908674758023637917185727135744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558058041256 : Int) * 382736614744314113176840349664126786582792292589409628745633541443850292960609156597161852965298551004370625982820908674758023637917185727135744000000000000000000000 ≤ (542355210460008358731786997140730533695133018602909130962090479334741658175225731828260274741653772418371344968979086187740377191366427029122085971109227537088424371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200515820248689478800168260094020345979897540293716036354004611571354546379140279476181464809820579820098403947875381896525470906071118462666013598056891805278928896 rfl
  have hInt114 : (542355210460008358731786997140730533695133018602909130962090479334741658175225731828260274741653772418371344968979086187740377191366427029122085971109227537088424371 : Int) * 1099511627776 < ((1558058041256 : Int)+1) * 382736614744314113176840349664126786582792292589409628745633541443850292960609156597161852965298551004370625982820908674758023637917185727135744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182220794495624634376672089570106440602894752295693592391628929872495746581468877120980388155477971184272222034945526778232552731846067264469730401943108194721071103 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) + ((q11EdgeS000G023082P01LogK : Rat) * L2.lo))) = N3.frac (1558058041256) 1099511627776 := root129_rdn_cert (1558058041256 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1148209844232942339530521048992380359748376877768228886236900624331550878881827469791485558895895653013111877948462726024274070913751557181407232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558058041258 : Int)-1) * 1148209844232942339530521048992380359748376877768228886236900624331550878881827469791485558895895653013111877948462726024274070913751557181407232000000000000000000000 < (1627065631381037742538160998590981129055507493592665524605329395372790110596048704708369922166688444863873198958379003430723414192743016296152829822957424189983556327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 566776035479130796650226813246290177241553137210631050421779544599622951737840383512944105457225028204919232800291625085867486642108696334464741472938291773153738751 rfl
  have hInt118 : (1627065631381037742538160998590981129055507493592665524605329395372790110596048704708369922166688444863873198958379003430723414192743016296152829822957424189983556327 : Int) * 1099511627776 ≤ (1558058041258 : Int) * 1148209844232942339530521048992380359748376877768228886236900624331550878881827469791485558895895653013111877948462726024274070913751557181407232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581433808753811542880294235746090182506823740557597835815121079731927927143987086278541453438670624808192645148171100938406584271642860846942490527061708226846261248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) + ((q11EdgeS000G023082P01LogUp - q11EdgeS000G023082P01LogDown) / q11EdgeS000G023082P01LogDown)) + ((q11EdgeS000G023082P01LogK : Rat) * L2.hi))) = N3.frac (1558058041258) 1099511627776 := root129_rup_cert (1558058041258 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G023082P01LogPositive.lo = N3.frac (194757255157) (137438953472) := rfl
  have hBridge121 : q11EdgeS000G023082P01LogPositive.hi = N3.frac (779029020629) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558058041256 : Int) * 137438953472 = (194757255157 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) + ((q11EdgeS000G023082P01LogK : Rat) * L2.lo))) = q11EdgeS000G023082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558058041258 : Int) * 549755813888 = (779029020629 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G023082P01LogY * q11EdgeS000G023082P01LogP6) / ((1 : Rat) - (q11EdgeS000G023082P01LogY ^ 2))))) + ((q11EdgeS000G023082P01LogUp - q11EdgeS000G023082P01LogDown) / q11EdgeS000G023082P01LogDown)) + ((q11EdgeS000G023082P01LogK : Rat) * L2.hi))) = q11EdgeS000G023082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G023082P01LogValue : QI := ⟨((194757255157 : Rat) / 137438953472), ((779029020629 : Rat) / 549755813888)⟩
theorem q11EdgeS000G023082P01LogValue_exact : logI q11EdgeS000G023082P01LogArgument = q11EdgeS000G023082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G023082P01LogArgument q11EdgeS000G023082P01LogK q11EdgeS000G023082P01LogPositive q11EdgeS000G023082P01LogValue q11EdgeS000G023082P01LogK_exact q11EdgeS000G023082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P01LogArgument = N3.frac (1612342449483475265878327980364611103931809) (390878904389353386098479295323071006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390878904389353386098479295323071006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390878904389353386098479295323071006249999 rfl
  have hInt7 : (0 : Int) * 390878904389353386098479295323071006250000 < (1612342449483475265878327980364611103931809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612342449483475265878327980364611103931808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G023082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P01LogPositive.lo = N3.frac (194757255157) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G023082P01LogPositive.hi = N3.frac (779029020629) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G023082P01LogValue.lo = N3.frac (194757255157) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G023082P01LogValue.hi = N3.frac (779029020629) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (194757255157 : Int) * 137438953472 = (194757255157 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G023082P01LogPositive.lo = q11EdgeS000G023082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779029020629 : Int) * 549755813888 = (779029020629 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G023082P01LogPositive.hi = q11EdgeS000G023082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G023082P01AtanMagnitude : Rat := ((1269518336861586640303 : Rat) / 25800035962500000000)
def q11EdgeS000G023082P01AtanReduced : Rat := ((25800035962500000000 : Rat) / 1269518336861586640303)
def q11EdgeS000G023082P01AtanRatio : Rat := ((25800035962500000000 : Rat) / 1269518336861586640303)
def q11EdgeS000G023082P01AtanDown : Rat := ((22345041197 : Rat) / 1099511627776)
def q11EdgeS000G023082P01AtanUp : Rat := ((11172520599 : Rat) / 549755813888)
def q11EdgeS000G023082P01AtanIndex : Nat := 0
theorem q11EdgeS000G023082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G023082P01AtanArgument = q11EdgeS000G023082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G023082P01AtanArgument = N3.frac (1269518336861586640303) (25800035962500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt5 : (0 : Int) * 25800035962500000000 ≤ (1269518336861586640303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269518336861586640303 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G023082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G023082P01AtanMagnitude = N3.frac (1269518336861586640303) (25800035962500000000) := rfl
  have hInt8 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269518336861586640303 : Int) * 25800035962500000000 = (1269518336861586640303 : Int) * 25800035962500000000 := rfl
  have hBridge11 : q11EdgeS000G023082P01AtanArgument = q11EdgeS000G023082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G023082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G023082P01AtanMagnitude = q11EdgeS000G023082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G023082P01AtanMagnitude = N3.frac (1269518336861586640303) (25800035962500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt5 : (1 : Int) * 25800035962500000000 < (1269518336861586640303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1243718300899086640302 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25800035962500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25800035962500000000 * (1269518336861586640303 : Int) = (25800035962500000000 : Int) * 1 * (1269518336861586640303 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G023082P01AtanMagnitude) = N3.frac (25800035962500000000) (1269518336861586640303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G023082P01AtanReduced = N3.frac (25800035962500000000) (1269518336861586640303) := rfl
  have hInt14 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25800035962500000000 : Int) * 1269518336861586640303 = (25800035962500000000 : Int) * 1269518336861586640303 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G023082P01AtanMagnitude) = q11EdgeS000G023082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G023082P01AtanIndex_exact : atIdx q11EdgeS000G023082P01AtanReduced = q11EdgeS000G023082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G023082P01AtanReduced = N3.frac (25800035962500000000) (1269518336861586640303) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269518336861586640303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269518336861586640302 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25800035962500000000 : Int) * 8 < (1 : Int) * 1269518336861586640303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063118049161586640302 rfl
  have hBridge13 : q11EdgeS000G023082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G023082P01AtanIndex]
theorem q11EdgeS000G023082P01AtanRatio_exact : (q11EdgeS000G023082P01AtanReduced - (q11EdgeS000G023082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G023082P01AtanReduced * ((q11EdgeS000G023082P01AtanIndex : Rat) / 4)) = q11EdgeS000G023082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G023082P01AtanReduced = N3.frac (25800035962500000000) (1269518336861586640303) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G023082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G023082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G023082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25800035962500000000 : Int) * 1 - (0 : Int) * 1269518336861586640303) * (1269518336861586640303 : Int) = (25800035962500000000 : Int) * 1269518336861586640303 * 1 := rfl
  have hBridge16 : (q11EdgeS000G023082P01AtanReduced - ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (25800035962500000000) (1269518336861586640303) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25800035962500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269518336861586640303 * 1 := rfl
  have hBridge22 : (q11EdgeS000G023082P01AtanReduced * ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G023082P01AtanReduced * ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25800035962500000000 : Int) * 1 * (1269518336861586640303 : Int) = (25800035962500000000 : Int) * 1269518336861586640303 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P01AtanReduced - ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P01AtanReduced * ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25800035962500000000) (1269518336861586640303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G023082P01AtanRatio = N3.frac (25800035962500000000) (1269518336861586640303) := rfl
  have hInt35 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269518336861586640303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25800035962500000000 : Int) * 1269518336861586640303 = (25800035962500000000 : Int) * 1269518336861586640303 := rfl
  have hBridge38 : ((q11EdgeS000G023082P01AtanReduced - ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G023082P01AtanReduced * ((q11EdgeS000G023082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G023082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G023082P01AtanDown_exact : rdn q11EdgeS000G023082P01AtanRatio = q11EdgeS000G023082P01AtanDown := by
  have hBridge1 : q11EdgeS000G023082P01AtanRatio = N3.frac (25800035962500000000) (1269518336861586640303) := rfl
  have hInt2 : 0 < (1269518336861586640303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22345041197 : Int) * 1269518336861586640303 ≤ (25800035962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 288636730044644437309 rfl
  have hInt4 : (25800035962500000000 : Int) * 1099511627776 < ((22345041197 : Int)+1) * 1269518336861586640303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980881606816942202993 rfl
  have hBridge5 : (rdn q11EdgeS000G023082P01AtanRatio) = N3.frac (22345041197) 1099511627776 := root129_rdn_cert (22345041197 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22345041197 : Int) * 1099511627776 = (22345041197 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G023082P01AtanRatio) = q11EdgeS000G023082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G023082P01AtanUp_exact : rup q11EdgeS000G023082P01AtanRatio = q11EdgeS000G023082P01AtanUp := by
  have hBridge1 : q11EdgeS000G023082P01AtanRatio = N3.frac (25800035962500000000) (1269518336861586640303) := rfl
  have hInt2 : 0 < (1269518336861586640303 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22345041198 : Int)-1) * 1269518336861586640303 < (25800035962500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288636730044644437308 rfl
  have hInt4 : (25800035962500000000 : Int) * 1099511627776 ≤ (22345041198 : Int) * 1269518336861586640303 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 980881606816942202994 rfl
  have hBridge5 : (rup q11EdgeS000G023082P01AtanRatio) = N3.frac (22345041198) 1099511627776 := root129_rup_cert (22345041198 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G023082P01AtanUp = N3.frac (11172520599) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22345041198 : Int) * 549755813888 = (11172520599 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G023082P01AtanRatio) = q11EdgeS000G023082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G023082P01AtanH0 : Rat := ((8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G023082P01AtanH1 : Rat := ((2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G023082P01AtanH2 : Rat := ((1224063916014652370734741017521992317333586947477811551350375873365185507613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G023082P01AtanH3 : Rat := ((144642199238168767409996723171806384912358802509359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G023082P01AtanH4 : Rat := ((13293690307966060277032655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G023082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G023082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G023082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G023082P01AtanP1 : Rat := ((499300866095627192809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G023082P01AtanP2 : Rat := ((249301354883843436374509905192529661310481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G023082P01AtanP3 : Rat := ((124476382412316345921230926077362339259736202365134834199531129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G023082P01AtanP4 : Rat := ((62151165546920047605535560924120889482785639239009135076640500112938524450280451361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G023082P01AtanP5 : Rat := ((31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G023082P01AtanP6 : Rat := ((15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G023082P01AtanH6_exact : hsum (-q11EdgeS000G023082P01AtanDown ^ 2) 6 0 = q11EdgeS000G023082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge8 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (-499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G023082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G023082P01AtanH5_exact : hsum (-q11EdgeS000G023082P01AtanDown ^ 2) 5 1 = q11EdgeS000G023082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge8 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (-499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-499300866095627192809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH6)) = q11EdgeS000G023082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P01AtanDown ^ 2) 5 0 q11EdgeS000G023082P01AtanH6 q11EdgeS000G023082P01AtanH5 q11EdgeS000G023082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d9d8bed84545f22d : q11EdgeS000G023082P01AtanH4 = N3.frac (13293690307966060277032655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanH4_exact : hsum (-q11EdgeS000G023082P01AtanDown ^ 2) 4 2 = q11EdgeS000G023082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge8 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (-499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P01AtanH4 = N3.frac (13293690307966060277032655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9d8bed84545f22d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-499300866095627192809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-499300866095627192809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH5) = N3.frac (-499300866095627192809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-499300866095627192809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293690307966060277032655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH5)) = N3.frac (13293690307966060277032655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293690307966060277032655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293690307966060277032655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH5)) = q11EdgeS000G023082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P01AtanDown ^ 2) 4 1 q11EdgeS000G023082P01AtanH5 q11EdgeS000G023082P01AtanH4 q11EdgeS000G023082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6f39659da47db7b5 : q11EdgeS000G023082P01AtanH3 = N3.frac (144642199238168767409996723171806384912358802509359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanH3_exact : hsum (-q11EdgeS000G023082P01AtanDown ^ 2) 3 3 = q11EdgeS000G023082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge8 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (-499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P01AtanH3 = N3.frac (144642199238168767409996723171806384912358802509359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f39659da47db7b5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P01AtanH4 = N3.frac (13293690307966060277032655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9d8bed84545f22d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-499300866095627192809 : Int) * (13293690307966060277032655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6637551084374498881153609586519147654074177895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH4) = N3.frac (-6637551084374498881153609586519147654074177895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6637551084374498881153609586519147654074177895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144642199238168767409996723171806384912358802509359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH4)) = N3.frac (144642199238168767409996723171806384912358802509359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144642199238168767409996723171806384912358802509359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144642199238168767409996723171806384912358802509359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH4)) = q11EdgeS000G023082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P01AtanDown ^ 2) 3 2 q11EdgeS000G023082P01AtanH4 q11EdgeS000G023082P01AtanH3 q11EdgeS000G023082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2cac930cdfa902d9 : q11EdgeS000G023082P01AtanH2 = N3.frac (1224063916014652370734741017521992317333586947477811551350375873365185507613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanH2_exact : hsum (-q11EdgeS000G023082P01AtanDown ^ 2) 2 4 = q11EdgeS000G023082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge8 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (-499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P01AtanH2 = N3.frac (1224063916014652370734741017521992317333586947477811551350375873365185507613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cac930cdfa902d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P01AtanH3 = N3.frac (144642199238168767409996723171806384912358802509359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6f39659da47db7b5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-499300866095627192809 : Int) * (144642199238168767409996723171806384912358802509359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-72219975353593933296830098570042826971878611398477325579444826119999431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH3) = N3.frac (-72219975353593933296830098570042826971878611398477325579444826119999431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-72219975353593933296830098570042826971878611398477325579444826119999431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224063916014652370734741017521992317333586947477811551350375873365185507613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH3)) = N3.frac (1224063916014652370734741017521992317333586947477811551350375873365185507613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224063916014652370734741017521992317333586947477811551350375873365185507613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224063916014652370734741017521992317333586947477811551350375873365185507613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH3)) = q11EdgeS000G023082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P01AtanDown ^ 2) 2 3 q11EdgeS000G023082P01AtanH3 q11EdgeS000G023082P01AtanH2 q11EdgeS000G023082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_774942e7467a4585 : q11EdgeS000G023082P01AtanH1 = N3.frac (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanH1_exact : hsum (-q11EdgeS000G023082P01AtanDown ^ 2) 1 5 = q11EdgeS000G023082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge8 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (-499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P01AtanH1 = N3.frac (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_774942e7467a4585
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P01AtanH2 = N3.frac (1224063916014652370734741017521992317333586947477811551350375873365185507613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2cac930cdfa902d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-499300866095627192809 : Int) * (1224063916014652370734741017521992317333586947477811551350375873365185507613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-611176173422520993504081991459811966367263180489443455172072584467093256158734855062560888354917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH2) = N3.frac (-611176173422520993504081991459811966367263180489443455172072584467093256158734855062560888354917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-611176173422520993504081991459811966367263180489443455172072584467093256158734855062560888354917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH2)) = N3.frac (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH2)) = q11EdgeS000G023082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P01AtanDown ^ 2) 1 4 q11EdgeS000G023082P01AtanH2 q11EdgeS000G023082P01AtanH1 q11EdgeS000G023082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a9bcd8b4a02ee8e1 : q11EdgeS000G023082P01AtanH0 = N3.frac (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanH0_exact : hsum (-q11EdgeS000G023082P01AtanDown ^ 2) 0 6 = q11EdgeS000G023082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge8 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (-499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G023082P01AtanH0 = N3.frac (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9bcd8b4a02ee8e1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G023082P01AtanH1 = N3.frac (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_774942e7467a4585
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-499300866095627192809 : Int) * (2466453850315228624172745988634372880399756460141444505833660984450196690020481100421458649523390363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1231502543647288082936035398795851515328633324776505932264278218657524965439919480911629421039162612940948364197973499667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH1) = N3.frac (-1231502543647288082936035398795851515328633324776505932264278218657524965439919480911629421039162612940948364197973499667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1231502543647288082936035398795851515328633324776505932264278218657524965439919480911629421039162612940948364197973499667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH1)) = N3.frac (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G023082P01AtanDown ^ 2)) * q11EdgeS000G023082P01AtanH1)) = q11EdgeS000G023082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G023082P01AtanDown ^ 2) 0 5 q11EdgeS000G023082P01AtanH1 q11EdgeS000G023082P01AtanH0 q11EdgeS000G023082P01AtanH1_exact hBridge33
theorem q11EdgeS000G023082P01AtanP0_exact : (q11EdgeS000G023082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G023082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G023082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c53b10fd86f6d57 : q11EdgeS000G023082P01AtanP1 = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanP1_exact : (q11EdgeS000G023082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G023082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G023082P01AtanP1 = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c53b10fd86f6d57
  have hBridge2 : q11EdgeS000G023082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge10 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (499300866095627192809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01AtanP0 * (q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (499300866095627192809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (499300866095627192809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P01AtanP0 * (q11EdgeS000G023082P01AtanDown ^ 2)) = q11EdgeS000G023082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01AtanDown ^ 2) 0 q11EdgeS000G023082P01AtanP0 q11EdgeS000G023082P01AtanP1 q11EdgeS000G023082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f916bfb4bc4d8b65 : q11EdgeS000G023082P01AtanP2 = N3.frac (249301354883843436374509905192529661310481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanP2_exact : (q11EdgeS000G023082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G023082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G023082P01AtanP2 = N3.frac (249301354883843436374509905192529661310481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f916bfb4bc4d8b65
  have hBridge2 : q11EdgeS000G023082P01AtanP1 = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c53b10fd86f6d57
  have hBridge3 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge10 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (499300866095627192809 : Int) * (499300866095627192809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (249301354883843436374509905192529661310481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01AtanP1 * (q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (249301354883843436374509905192529661310481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249301354883843436374509905192529661310481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (249301354883843436374509905192529661310481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P01AtanP1 * (q11EdgeS000G023082P01AtanDown ^ 2)) = q11EdgeS000G023082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01AtanDown ^ 2) 1 q11EdgeS000G023082P01AtanP1 q11EdgeS000G023082P01AtanP2 q11EdgeS000G023082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3efa1c62083cecd7 : q11EdgeS000G023082P01AtanP3 = N3.frac (124476382412316345921230926077362339259736202365134834199531129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanP3_exact : (q11EdgeS000G023082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G023082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G023082P01AtanP3 = N3.frac (124476382412316345921230926077362339259736202365134834199531129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3efa1c62083cecd7
  have hBridge2 : q11EdgeS000G023082P01AtanP2 = N3.frac (249301354883843436374509905192529661310481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f916bfb4bc4d8b65
  have hBridge3 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge10 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249301354883843436374509905192529661310481 : Int) * (499300866095627192809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (124476382412316345921230926077362339259736202365134834199531129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01AtanP2 * (q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (124476382412316345921230926077362339259736202365134834199531129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124476382412316345921230926077362339259736202365134834199531129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (124476382412316345921230926077362339259736202365134834199531129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P01AtanP2 * (q11EdgeS000G023082P01AtanDown ^ 2)) = q11EdgeS000G023082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01AtanDown ^ 2) 2 q11EdgeS000G023082P01AtanP2 q11EdgeS000G023082P01AtanP3 q11EdgeS000G023082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_14465e8c59842a42 : q11EdgeS000G023082P01AtanP4 = N3.frac (62151165546920047605535560924120889482785639239009135076640500112938524450280451361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanP4_exact : (q11EdgeS000G023082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G023082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G023082P01AtanP4 = N3.frac (62151165546920047605535560924120889482785639239009135076640500112938524450280451361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14465e8c59842a42
  have hBridge2 : q11EdgeS000G023082P01AtanP3 = N3.frac (124476382412316345921230926077362339259736202365134834199531129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3efa1c62083cecd7
  have hBridge3 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge10 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124476382412316345921230926077362339259736202365134834199531129 : Int) * (499300866095627192809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (62151165546920047605535560924120889482785639239009135076640500112938524450280451361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01AtanP3 * (q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (62151165546920047605535560924120889482785639239009135076640500112938524450280451361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62151165546920047605535560924120889482785639239009135076640500112938524450280451361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (62151165546920047605535560924120889482785639239009135076640500112938524450280451361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P01AtanP3 * (q11EdgeS000G023082P01AtanDown ^ 2)) = q11EdgeS000G023082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01AtanDown ^ 2) 3 q11EdgeS000G023082P01AtanP3 q11EdgeS000G023082P01AtanP4 q11EdgeS000G023082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_18e5c2f17edcda44 : q11EdgeS000G023082P01AtanP5 = N3.frac (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanP5_exact : (q11EdgeS000G023082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G023082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G023082P01AtanP5 = N3.frac (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18e5c2f17edcda44
  have hBridge2 : q11EdgeS000G023082P01AtanP4 = N3.frac (62151165546920047605535560924120889482785639239009135076640500112938524450280451361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_14465e8c59842a42
  have hBridge3 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge10 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62151165546920047605535560924120889482785639239009135076640500112938524450280451361 : Int) * (499300866095627192809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01AtanP4 * (q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P01AtanP4 * (q11EdgeS000G023082P01AtanDown ^ 2)) = q11EdgeS000G023082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01AtanDown ^ 2) 4 q11EdgeS000G023082P01AtanP4 q11EdgeS000G023082P01AtanP5 q11EdgeS000G023082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8bf7649609883dca : q11EdgeS000G023082P01AtanP6 = N3.frac (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanP6_exact : (q11EdgeS000G023082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G023082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G023082P01AtanP6 = N3.frac (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8bf7649609883dca
  have hBridge2 : q11EdgeS000G023082P01AtanP5 = N3.frac (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_18e5c2f17edcda44
  have hBridge3 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (22345041197 : Int) * (22345041197 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (499300866095627192809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G023082P01AtanDown ^ 2) = (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanDown) := pow_two q11EdgeS000G023082P01AtanDown
  have hBridge10 : (q11EdgeS000G023082P01AtanDown ^ 2) = N3.frac (499300866095627192809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31032130786429884893264533291691328267642036281795764735602620671149529159065361860589108082421893463049 : Int) * (499300866095627192809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G023082P01AtanP5 * (q11EdgeS000G023082P01AtanDown ^ 2)) = N3.frac (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G023082P01AtanP5 * (q11EdgeS000G023082P01AtanDown ^ 2)) = q11EdgeS000G023082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G023082P01AtanDown ^ 2) 5 q11EdgeS000G023082P01AtanP5 q11EdgeS000G023082P01AtanP6 q11EdgeS000G023082P01AtanP5_exact hBridge19
def q11EdgeS000G023082P01AtanSeries : QI := ⟨((3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Rat) / (45045 * 2 ^ 520)), ((3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082P01AtanShifted : QI := ⟨((3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Rat) / (45045 * 2 ^ 520)), ((3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G023082P01AtanPositive : QI := ⟨((4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G023082P01AtanValue : QI := ⟨((1704766860475 : Rat) / 1099511627776), ((1704766860477 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_47e9a9234dba6138 : q11EdgeS000G023082P01AtanSeries.lo = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19c02924734872d9 : q11EdgeS000G023082P01AtanSeries.hi = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanSeries_exact : atser q11EdgeS000G023082P01AtanRatio = q11EdgeS000G023082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G023082P01AtanRatio q11EdgeS000G023082P01AtanDown q11EdgeS000G023082P01AtanUp q11EdgeS000G023082P01AtanH0 q11EdgeS000G023082P01AtanP6 q11EdgeS000G023082P01AtanSeries
    q11EdgeS000G023082P01AtanDown_exact q11EdgeS000G023082P01AtanUp_exact q11EdgeS000G023082P01AtanH0_exact q11EdgeS000G023082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P01AtanDown = N3.frac (22345041197) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G023082P01AtanUp = N3.frac (11172520599) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G023082P01AtanH0 = N3.frac (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9bcd8b4a02ee8e1
  have hBridge7 : q11EdgeS000G023082P01AtanP6 = N3.frac (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8bf7649609883dca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (22345041197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22345041197 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G023082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (22345041197 : Int) * (8946264325027490975074823895591640293037101938828482966025970392194686485322914819910809519694638423312463542521372091048173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (199904644901990683995592640104515229036719195072611025792863059785492516759039667499028874583196478428936123061200620627437460596583081 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanH0) = N3.frac (199904644901990683995592640104515229036719195072611025792863059785492516759039667499028874583196478428936123061200620627437460596583081) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (22345041197 : Int) * (15494369778457218129475334443075194719249914579467162326931306584105535838339291936159023924596760400383203370307843440014641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (346222331021178302205141628125868277370436190216924672503966428210875543703451410377283283538423232759300893896358008239353351428165277 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanP6) = N3.frac (346222331021178302205141628125868277370436190216924672503966428210875543703451410377283283538423232759300893896358008239353351428165277) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (346222331021178302205141628125868277370436190216924672503966428210875543703451410377283283538423232759300893896358008239353351428165277 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (346222331021178302205141628125868277370436190216924672503966428210875543703451410377283283538423232759300893896358008239353351428165277 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanP6) / (13 : Rat)) = N3.frac (346222331021178302205141628125868277370436190216924672503966428210875543703451410377283283538423232759300893896358008239353351428165277) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((199904644901990683995592640104515229036719195072611025792863059785492516759039667499028874583196478428936123061200620627437460596583081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (346222331021178302205141628125868277370436190216924672503966428210875543703451410377283283538423232759300893896358008239353351428165277 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanH0) - ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanP6) / (13 : Rat))) = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((199904644901990683995592640104515229036719195072611025792863059785492516759039667499028874583196478428936123061200620627437460596583081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (346222331021178302205141628125868277370436190216924672503966428210875543703451410377283283538423232759300893896358008239353351428165277 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3141708526877836360846388181667177392772047419883931620236514835554825867484858276831821542569667251230164137497207736670547913660552016891014638494249314192133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanH0) + ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanP6) / (13 : Rat))) = N3.frac (3141708526877836360846388181667177392772047419883931620236514835554825867484858276831821542569667251230164137497207736670547913660552016891014638494249314192133) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11172520599 : Int) * 1099511627776 - (22345041197 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G023082P01AtanUp - q11EdgeS000G023082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3141708526877836360846388181667177392772047419883931620236514835554825867484858276831821542569667251230164137497207736670547913660552016891014638494249314192133 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanH0) + ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P01AtanUp - q11EdgeS000G023082P01AtanDown)) = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G023082P01AtanSeries.lo = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47e9a9234dba6138
  have hBridge52 : q11EdgeS000G023082P01AtanSeries.hi = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c02924734872d9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanH0) - ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanP6) / (13 : Rat))) = q11EdgeS000G023082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanH0) + ((q11EdgeS000G023082P01AtanDown * q11EdgeS000G023082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G023082P01AtanUp - q11EdgeS000G023082P01AtanDown)) = q11EdgeS000G023082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d1b87d7ecd61a337 : q11EdgeS000G023082P01AtanShifted.lo = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9ef0cf2c9dd57312 : q11EdgeS000G023082P01AtanShifted.hi = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanShifted_exact : atanS q11EdgeS000G023082P01AtanReduced = q11EdgeS000G023082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G023082P01AtanReduced q11EdgeS000G023082P01AtanRatio q11EdgeS000G023082P01AtanIndex q11EdgeS000G023082P01AtanSeries q11EdgeS000G023082P01AtanShifted
    q11EdgeS000G023082P01AtanIndex_exact q11EdgeS000G023082P01AtanRatio_exact q11EdgeS000G023082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P01AtanSeries.lo = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47e9a9234dba6138
  have hBridge5 : q11EdgeS000G023082P01AtanSeries.hi = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19c02924734872d9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G023082P01AtanSeries.lo) = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G023082P01AtanSeries.hi) = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G023082P01AtanShifted.lo = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1b87d7ecd61a337
  have hBridge17 : q11EdgeS000G023082P01AtanShifted.hi = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ef0cf2c9dd57312
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G023082P01AtanSeries.lo) = q11EdgeS000G023082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G023082P01AtanSeries.hi) = q11EdgeS000G023082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G023082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_db9d2a813b30e9f9 : q11EdgeS000G023082P01AtanPositive.lo = N3.frac (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b63609cad56a9b58 : q11EdgeS000G023082P01AtanPositive.hi = N3.frac (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G023082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G023082P01AtanPositive_exact : atanP q11EdgeS000G023082P01AtanMagnitude = q11EdgeS000G023082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G023082P01AtanMagnitude q11EdgeS000G023082P01AtanReduced q11EdgeS000G023082P01AtanShifted q11EdgeS000G023082P01AtanPositive
    q11EdgeS000G023082P01AtanReduced_exact q11EdgeS000G023082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P01AtanMagnitude = N3.frac (1269518336861586640303) (25800035962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt7 : (1 : Int) * 25800035962500000000 < (1269518336861586640303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1243718300899086640302 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G023082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G023082P01AtanShifted.lo = N3.frac (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1b87d7ecd61a337
  have hBridge24 : q11EdgeS000G023082P01AtanShifted.hi = N3.frac (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ef0cf2c9dd57312
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3141708527018455524295372051729761439988080596126377223572858461045276592731183146806957884927986439642659133338102140782911674988877470955488179305871155170053 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P01AtanShifted.hi) = N3.frac (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3141708526877836360843988860913200627137765788401019353074337712756622579504405789484320175051802332956249564342286463667525958465850255893915919768852128822523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P01AtanShifted.lo) = N3.frac (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G023082P01AtanPositive.lo = N3.frac (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db9d2a813b30e9f9
  have hBridge46 : q11EdgeS000G023082P01AtanPositive.hi = N3.frac (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63609cad56a9b58
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G023082P01AtanShifted.hi) = q11EdgeS000G023082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G023082P01AtanShifted.lo) = q11EdgeS000G023082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G023082P01AtanValue_exact : atanI q11EdgeS000G023082P01AtanArgument = q11EdgeS000G023082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G023082P01AtanArgument q11EdgeS000G023082P01AtanMagnitude q11EdgeS000G023082P01AtanPositive q11EdgeS000G023082P01AtanValue
    q11EdgeS000G023082P01AtanMagnitude_exact q11EdgeS000G023082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P01AtanArgument = N3.frac (1269518336861586640303) (25800035962500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25800035962500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25800035962499999999 rfl
  have hInt7 : (0 : Int) * 25800035962500000000 ≤ (1269518336861586640303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269518336861586640303 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G023082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G023082P01AtanPositive.lo = N3.frac (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db9d2a813b30e9f9
  have hBridge10 : q11EdgeS000G023082P01AtanPositive.hi = N3.frac (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b63609cad56a9b58
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1704766860475 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1224312485445328527427153689951657079031791237037691561759281533562553772984451765244862844162095909581040210065351692282003039613721654344613066334492309440112748749737951232 rfl
  have hInt13 : (4572351261055059142382392567970201856303106094873208255769053153012950619848873025017743263573180853940625710709326666306688183275416621127710423827297406798018177641497561807 : Int) * 1099511627776 < ((1704766860475 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1724685113208305683267728907920326997200181582242505507086215659955253164196519541249475182014311145596193603665167175690200786808466496257130604170776528959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G023082P01AtanPositive.lo) = N3.frac (1704766860475) 1099511627776 := root129_rdn_cert (1704766860475 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1704766860477 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1224312501707931680621454995082363565605519732697472871577044530552255501906341549880891024523555875234915878099141679645750812065590683626233905616286901945878453218101428223 rfl
  have hInt17 : (4572351261057741240088699887941630138075313624159820027623039416879871892005439861825378946472971668318526050151194565785367201246257081965785635531754444092384508603887187249 : Int) * 1099511627776 ≤ (1704766860477 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1724685096945702530073427602789620510626453086582724197268452662965551435274629756613447001652851179942317935631377188326453014356597466975509764888981936454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G023082P01AtanPositive.hi) = N3.frac (1704766860477) 1099511627776 := root129_rup_cert (1704766860477 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G023082P01AtanValue.lo = N3.frac (1704766860475) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G023082P01AtanValue.hi = N3.frac (1704766860477) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704766860475 : Int) * 1099511627776 = (1704766860475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G023082P01AtanPositive.lo) = q11EdgeS000G023082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704766860477 : Int) * 1099511627776 = (1704766860477 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G023082P01AtanPositive.hi) = q11EdgeS000G023082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G023082P01 : EV := ⟨⟨((-18137881195 : Rat) / 34359738368), ((-580412198237 : Rat) / 1099511627776)⟩, ⟨((194757255157 : Rat) / 274877906944), ((779029020629 : Rat) / 1099511627776)⟩, ⟨((1704766860475 : Rat) / 1099511627776), ((1704766860477 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G023082P01AtU_exact : edge q11EdgeS000G023082P01U q11EdgeS000G023082Y = q11EdgeS000G023082P01 := by
  refine q11Edge082_exact q11EdgeS000G023082P01U q11EdgeS000G023082Y q11EdgeS000G023082P01LogArgument q11EdgeS000G023082P01AtanArgument q11EdgeS000G023082P01LogValue q11EdgeS000G023082P01AtanValue q11EdgeS000G023082P01
    q11EdgeS000G023082P01LogArgument_exact q11EdgeS000G023082P01AtanArgument_exact q11EdgeS000G023082P01LogValue_exact q11EdgeS000G023082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G023082P01U = N3.frac (1269518336861586640303) (625203090514876922500) := rfl
  have hBridge5 : q11EdgeS000G023082Y = N3.frac (10320014385000000) (250081236205950769) := rfl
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
  have hInt17 : 0 < (625203090514876922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625203090514876922499 rfl
  have hInt18 : (0 : Int) * 625203090514876922500 ≤ (1269518336861586640303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269518336861586640303 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G023082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250081236205950769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250081236205950768 rfl
  have hInt22 : (0 : Int) * 250081236205950769 ≤ (10320014385000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10320014385000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G023082P01LogValue.lo = N3.frac (194757255157) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G023082P01LogValue.hi = N3.frac (779029020629) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (194757255157 : Int) * (274877906944 : Int) = (194757255157 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.lo) = N3.frac (194757255157) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779029020629 : Int) * (1099511627776 : Int) = (779029020629 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.hi) = N3.frac (779029020629) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G023082P01AtanValue.lo = N3.frac (1704766860475) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G023082P01AtanValue.hi = N3.frac (1704766860477) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((194757255157 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80120651787 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.lo) - (1 : Rat)) = N3.frac (-80120651787) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171854516935649547750568099840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269518336861586640303 : Int) * (-80120651787 : Int) * (171854516935649547750568099840000 : Int) = (-101714636604898549624047883171461 : Int) * 625203090514876922500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.lo) - (1 : Rat))) = N3.frac (-101714636604898549624047883171461) (171854516935649547750568099840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (10320014385000000 : Int) * (1704766860475 : Int) * (4296362923391238693764202496 : Int) = (274894039424582623951171875 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.lo) = N3.frac (274894039424582623951171875) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171854516935649547750568099840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171854516935649547750568099840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-101714636604898549624047883171461 : Int) * 4296362923391238693764202496 + (274894039424582623951171875 : Int) * 171854516935649547750568099840000) * (171854516935649547750568099840000 : Int) = (-90718875027915244666001008171461 : Int) * 171854516935649547750568099840000 * 4296362923391238693764202496 := rfl
  have hBridge57 : ((q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.lo)) = N3.frac (-90718875027915244666001008171461) (171854516935649547750568099840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779029020629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320482607147 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320482607147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625203090514876922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269518336861586640303 : Int) * (-320482607147 : Int) * (687418067742598191002272399360000 : Int) = (-406858546418324680159329946045541 : Int) * 625203090514876922500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.hi) - (1 : Rat))) = N3.frac (-406858546418324680159329946045541) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250081236205950769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (10320014385000000 : Int) * (1704766860477 : Int) * (4296362923391238693764202496 : Int) = (274894039424905124400703125 : Int) * 250081236205950769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.hi) = N3.frac (274894039424905124400703125) (4296362923391238693764202496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4296362923391238693764202496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687418067742598191002272399360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-406858546418324680159329946045541 : Int) * 4296362923391238693764202496 + (274894039424905124400703125 : Int) * 687418067742598191002272399360000) * (687418067742598191002272399360000 : Int) = (-362875500110339860255217446045541 : Int) * 687418067742598191002272399360000 * 4296362923391238693764202496 := rfl
  have hBridge77 : ((q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.hi)) = N3.frac (-362875500110339860255217446045541) (687418067742598191002272399360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171854516935649547750568099840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-580412198240 : Int) * 171854516935649547750568099840000 ≤ (-90718875027915244666001008171461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143054529689008097894030863499264 rfl
  have hInt80 : (-90718875027915244666001008171461 : Int) * 1099511627776 < ((-580412198240 : Int)+1) * 171854516935649547750568099840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28799987246641449856537236340735 rfl
  have hBridge81 : (rdn ((q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.lo))) = N3.frac (-580412198240) 1099511627776 := root129_rdn_cert (-580412198240 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687418067742598191002272399360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-580412198237 : Int)-1) * 687418067742598191002272399360000 < (-362875500110339860255217446045541 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649967035400614867445985191133183 rfl
  have hInt84 : (-362875500110339860255217446045541 : Int) * 1099511627776 ≤ (-580412198237 : Int) * 687418067742598191002272399360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37451032341983323556287208226816 rfl
  have hBridge85 : (rup ((q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.hi))) = N3.frac (-580412198237) 1099511627776 := root129_rup_cert (-580412198237 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G023082P01.g.lo = N3.frac (-18137881195) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-580412198240 : Int) * 34359738368 = (-18137881195 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.lo))) = q11EdgeS000G023082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G023082P01.g.hi = N3.frac (-580412198237) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-580412198237 : Int) * 1099511627776 = (-580412198237 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G023082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G023082Y * q11EdgeS000G023082P01AtanValue.hi))) = q11EdgeS000G023082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G023082P01.l.lo = N3.frac (194757255157) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (194757255157 : Int) * 274877906944 = (194757255157 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.lo) = q11EdgeS000G023082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G023082P01.l.hi = N3.frac (779029020629) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779029020629 : Int) * 1099511627776 = (779029020629 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G023082P01LogValue.hi) = q11EdgeS000G023082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G023082P01.a.lo = N3.frac (1704766860475) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704766860475 : Int) * 1099511627776 = (1704766860475 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G023082P01AtanValue.lo = q11EdgeS000G023082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G023082P01.a.hi = N3.frac (1704766860477) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704766860477 : Int) * 1099511627776 = (1704766860477 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G023082P01AtanValue.hi = q11EdgeS000G023082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G023082P01_exact : edge (q11EdgeS000G023082X - pinnedEdge 1) q11EdgeS000G023082Y = q11EdgeS000G023082P01 := by
  rw [q11EdgeS000G023082P01U_exact]
  exact q11EdgeS000G023082P01AtU_exact

end Li2Lean.P0.Q11Data
end
