/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G022.Coordinates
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
def q11EdgeS000G022082P03U : Rat := ((2226461361084854817279 : Rat) / 1250372341221807511250)
def q11EdgeS000G022082P03LogArgument : Rat := ((4959570935655425227122673903453452476963841 : Rat) / 1563430991692504235235291244546918876562500)
def q11EdgeS000G022082P03AtanArgument : Rat := ((742153787028284939093 : Rat) / 16467959637500000000)
theorem q11EdgeS000G022082P03U_exact : q11EdgeS000G022082X - pinnedEdge 3 = q11EdgeS000G022082P03U := by
  have hBridge1 : q11EdgeS000G022082X = N3.frac (12031776297393938047241) (5001489364887230045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5001489364887230045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031776297393938047241 : Int) * 32 - (20 : Int) * 5001489364887230045000) * (1250372341221807511250 : Int) = (2226461361084854817279 : Int) * 5001489364887230045000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G022082X - pinnedEdge 3) = N3.frac (2226461361084854817279) (1250372341221807511250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G022082P03U = N3.frac (2226461361084854817279) (1250372341221807511250) := rfl
  have hInt9 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226461361084854817279 : Int) * 1250372341221807511250 = (2226461361084854817279 : Int) * 1250372341221807511250 := rfl
  have hBridge12 : (q11EdgeS000G022082X - pinnedEdge 3) = q11EdgeS000G022082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G022082P03LogArgument_exact : q11EdgeS000G022082P03U ^ 2 + q11EdgeS000G022082Y ^ 2 = q11EdgeS000G022082P03LogArgument := by
  have hBridge1 : q11EdgeS000G022082P03U = N3.frac (2226461361084854817279) (1250372341221807511250) := rfl
  have hInt2 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226461361084854817279 : Int) * (2226461361084854817279 : Int) * (1563430991692504235235291244546918876562500 : Int) = (4957130192403824264940017653453452476963841 : Int) * 1250372341221807511250 * 1250372341221807511250 := rfl
  have hBridge6 : (q11EdgeS000G022082P03U * q11EdgeS000G022082P03U) = N3.frac (4957130192403824264940017653453452476963841) (1563430991692504235235291244546918876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03U ^ 2) = (q11EdgeS000G022082P03U * q11EdgeS000G022082P03U) := pow_two q11EdgeS000G022082P03U
  have hBridge8 : (q11EdgeS000G022082P03U ^ 2) = N3.frac (4957130192403824264940017653453452476963841) (1563430991692504235235291244546918876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt10 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39523103130000000 : Int) * (39523103130000000 : Int) * (1000595834683202710550586396510028081 : Int) = (1562075681024615796900000000000000 : Int) * 1000297872977446009 * 1000297872977446009 := rfl
  have hBridge14 : (q11EdgeS000G022082Y * q11EdgeS000G022082Y) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G022082Y ^ 2) = (q11EdgeS000G022082Y * q11EdgeS000G022082Y) := pow_two q11EdgeS000G022082Y
  have hBridge16 : (q11EdgeS000G022082Y ^ 2) = N3.frac (1562075681024615796900000000000000) (1000595834683202710550586396510028081) := hBridge15.trans hBridge14
  have hInt17 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000595834683202710550586396510028081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4957130192403824264940017653453452476963841 : Int) * 1000595834683202710550586396510028081 + (1562075681024615796900000000000000 : Int) * 1563430991692504235235291244546918876562500) * (1563430991692504235235291244546918876562500 : Int) = (4959570935655425227122673903453452476963841 : Int) * 1563430991692504235235291244546918876562500 * 1000595834683202710550586396510028081 := rfl
  have hBridge21 : ((q11EdgeS000G022082P03U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = N3.frac (4959570935655425227122673903453452476963841) (1563430991692504235235291244546918876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G022082P03LogArgument = N3.frac (4959570935655425227122673903453452476963841) (1563430991692504235235291244546918876562500) := rfl
  have hInt23 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4959570935655425227122673903453452476963841 : Int) * 1563430991692504235235291244546918876562500 = (4959570935655425227122673903453452476963841 : Int) * 1563430991692504235235291244546918876562500 := rfl
  have hBridge26 : ((q11EdgeS000G022082P03U ^ 2) + (q11EdgeS000G022082Y ^ 2)) = q11EdgeS000G022082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G022082P03AtanArgument_exact : q11EdgeS000G022082P03U / q11EdgeS000G022082Y = q11EdgeS000G022082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G022082P03U = N3.frac (2226461361084854817279) (1250372341221807511250) := rfl
  have hBridge2 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
  have hInt3 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (16467959637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (39523103130000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226461361084854817279 : Int) * 1000297872977446009 * (16467959637500000000 : Int) = (742153787028284939093 : Int) * 1250372341221807511250 * (39523103130000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G022082P03U / q11EdgeS000G022082Y) = N3.frac (742153787028284939093) (16467959637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G022082P03AtanArgument = N3.frac (742153787028284939093) (16467959637500000000) := rfl
  have hInt10 : (16467959637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16467959637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (742153787028284939093 : Int) * 16467959637500000000 = (742153787028284939093 : Int) * 16467959637500000000 := rfl
  have hBridge13 : (q11EdgeS000G022082P03U / q11EdgeS000G022082Y) = q11EdgeS000G022082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G022082P03LogK : Int := 2
def q11EdgeS000G022082P03LogDown : Rat := ((54498586977 : Rat) / 68719476736)
def q11EdgeS000G022082P03LogUp : Rat := ((871977391633 : Rat) / 1099511627776)
def q11EdgeS000G022082P03LogY : Rat := ((-14220889759 : Rat) / 123218063713)
theorem q11EdgeS000G022082P03LogK_exact : logRed q11EdgeS000G022082P03LogArgument = q11EdgeS000G022082P03LogK := by
  have hBridge1 : q11EdgeS000G022082P03LogArgument = N3.frac (4959570935655425227122673903453452476963841) (1563430991692504235235291244546918876562500) := rfl
  have hInt2 : (1563430991692504235235291244546918876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (126155912456825910217986688509542188375261 : Int) * 4959570935655425227122673903453452476963841 + (-400196235143471328620258356371058999627463 : Int) * 1563430991692504235235291244546918876562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G022082P03LogArgument.num = (4959570935655425227122673903453452476963841 : Int) ∧ q11EdgeS000G022082P03LogArgument.den = (1563430991692504235235291244546918876562500 : Nat) := N3.canonical hInt2 (126155912456825910217986688509542188375261) (-400196235143471328620258356371058999627463) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4959570935655425227122673903453452476963841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4959570935655425227122673903453452476963841 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4959570935655425227122673903453452476963841 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563430991692504235235291244546918876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563430991692504235235291244546918876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563430991692504235235291244546918876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126861983385008470470582489093837753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4959570935655425227122673903453452476963841 : Int) * 1 * (3126861983385008470470582489093837753125000 : Int) = (4959570935655425227122673903453452476963841 : Int) * 1563430991692504235235291244546918876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G022082P03LogArgument / pow2z (1 : Int)) = N3.frac (4959570935655425227122673903453452476963841) (3126861983385008470470582489093837753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3126861983385008470470582489093837753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126861983385008470470582489093837753124999 rfl
  have hInt41 : (4 : Int) * 3126861983385008470470582489093837753125000 < (4959570935655425227122673903453452476963841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2371264873426241799485691753985006418391522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G022082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G022082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G022082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4959570935655425227122673903453452476963841 : Int) - (Nat.log2 1563430991692504235235291244546918876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G022082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G022082P03LogDown_exact : rdn (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK) = q11EdgeS000G022082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogArgument = N3.frac (4959570935655425227122673903453452476963841) (1563430991692504235235291244546918876562500) := rfl
  have hInt10 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959570935655425227122673903453452476963841 : Int) * 1 * (6253723966770016940941164978187675506250000 : Int) = (4959570935655425227122673903453452476963841 : Int) * 1563430991692504235235291244546918876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK) = N3.frac (4959570935655425227122673903453452476963841) (6253723966770016940941164978187675506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6253723966770016940941164978187675506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871977391632 : Int) * 6253723966770016940941164978187675506250000 ≤ (4959570935655425227122673903453452476963841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2392332732776859568263938284481846503247616 rfl
  have hInt18 : (4959570935655425227122673903453452476963841 : Int) * 1099511627776 < ((871977391632 : Int)+1) * 6253723966770016940941164978187675506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3861391233993157372677226693705829003002383 rfl
  have hBridge19 : (rdn (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK)) = N3.frac (871977391632) 1099511627776 := root129_rdn_cert (871977391632 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P03LogDown = N3.frac (54498586977) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871977391632 : Int) * 68719476736 = (54498586977 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK)) = q11EdgeS000G022082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P03LogUp_exact : rup (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK) = q11EdgeS000G022082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G022082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G022082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G022082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogArgument = N3.frac (4959570935655425227122673903453452476963841) (1563430991692504235235291244546918876562500) := rfl
  have hInt10 : (1563430991692504235235291244546918876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6253723966770016940941164978187675506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959570935655425227122673903453452476963841 : Int) * 1 * (6253723966770016940941164978187675506250000 : Int) = (4959570935655425227122673903453452476963841 : Int) * 1563430991692504235235291244546918876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK) = N3.frac (4959570935655425227122673903453452476963841) (6253723966770016940941164978187675506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6253723966770016940941164978187675506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871977391633 : Int)-1) * 6253723966770016940941164978187675506250000 < (4959570935655425227122673903453452476963841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2392332732776859568263938284481846503247615 rfl
  have hInt18 : (4959570935655425227122673903453452476963841 : Int) * 1099511627776 ≤ (871977391633 : Int) * 6253723966770016940941164978187675506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3861391233993157372677226693705829003002384 rfl
  have hBridge19 : (rup (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK)) = N3.frac (871977391633) 1099511627776 := root129_rup_cert (871977391633 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G022082P03LogUp = N3.frac (871977391633) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871977391633 : Int) * 1099511627776 = (871977391633 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G022082P03LogArgument / pow2z q11EdgeS000G022082P03LogK)) = q11EdgeS000G022082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G022082P03LogY_exact : logCoordinate q11EdgeS000G022082P03LogDown = q11EdgeS000G022082P03LogY := by
  have hBridge1 : q11EdgeS000G022082P03LogDown = N3.frac (54498586977) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((54498586977 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-14220889759 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS000G022082P03LogDown - (1 : Rat)) = N3.frac (-14220889759) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((54498586977 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (123218063713 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS000G022082P03LogDown + (1 : Rat)) = N3.frac (123218063713) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-14220889759 : Int) * 68719476736 * (123218063713 : Int) = (-14220889759 : Int) * 68719476736 * (123218063713 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G022082P03LogDown - (1 : Rat)) / (q11EdgeS000G022082P03LogDown + (1 : Rat))) = N3.frac (-14220889759) (123218063713) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G022082P03LogDown = ((q11EdgeS000G022082P03LogDown - (1 : Rat)) / (q11EdgeS000G022082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G022082P03LogDown = N3.frac (-14220889759) (123218063713) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt23 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-14220889759 : Int) * 123218063713 = (-14220889759 : Int) * 123218063713 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G022082P03LogDown = q11EdgeS000G022082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G022082P03LogH0 : Rat := ((2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772 : Rat) / 2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785)
def q11EdgeS000G022082P03LogH1 : Rat := ((61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827 : Rat) / 184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265)
def q11EdgeS000G022082P03LogH2 : Rat := ((2448695890298002183242991272871766033290241874738276183325729968054112 : Rat) / 12126892233053624596589892551107998539674831746456907758593768422282185)
def q11EdgeS000G022082P03LogH3 : Rat := ((23059898571594357407029486970411654493479930735 : Rat) / 159746280197555848584381389700398890771556523573)
def q11EdgeS000G022082P03LogH4 : Rat := ((168829706826828880512788 : Rat) / 1503086431292911807290531)
def q11EdgeS000G022082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P03LogP1 : Rat := ((202233705537631078081 : Rat) / 15182691225180927346369)
def q11EdgeS000G022082P03LogP2 : Rat := ((40898471655481274975977016328538318642561 : Rat) / 230514112839185928693191038528714128097484161)
def q11EdgeS000G022082P03LogP3 : Rat := ((8271049473713751204517236685208732078545478457224170920805441 : Rat) / 3499824598283874342450185440435208813758970200997664576794738361409)
def q11EdgeS000G022082P03LogP4 : Rat := ((1672684983754205260951745242090894862812416573305621654213137572432944717680638721 : Rat) / 53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921)
def q11EdgeS000G022082P03LogP5 : Rat := ((338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401 : Rat) / 806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849)
def q11EdgeS000G022082P03LogP6 : Rat := ((68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481 : Rat) / 12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281)
theorem q11EdgeS000G022082P03LogH6_exact : hsum (q11EdgeS000G022082P03LogY ^ 2) 6 0 = q11EdgeS000G022082P03LogH6 := by
  have hBridge1 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt2 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge6 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge8 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G022082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G022082P03LogH5_exact : hsum (q11EdgeS000G022082P03LogY ^ 2) 5 1 = q11EdgeS000G022082P03LogH5 := by
  have hBridge1 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt2 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge6 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge8 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202233705537631078081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 15182691225180927346369 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH6)) = q11EdgeS000G022082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 5 0 q11EdgeS000G022082P03LogH6 q11EdgeS000G022082P03LogH5 q11EdgeS000G022082P03LogH6_exact hBridge32
theorem q11EdgeS000G022082P03LogH4_exact : hsum (q11EdgeS000G022082P03LogY ^ 2) 4 2 = q11EdgeS000G022082P03LogH4 := by
  have hBridge1 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt2 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge6 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge8 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogH4 = N3.frac (168829706826828880512788) (1503086431292911807290531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (167009603476990200810059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202233705537631078081 : Int) * (1 : Int) * (167009603476990200810059 : Int) = (202233705537631078081 : Int) * 15182691225180927346369 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH5) = N3.frac (202233705537631078081) (167009603476990200810059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (167009603476990200810059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1503086431292911807290531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 167009603476990200810059 + (202233705537631078081 : Int) * 9) * (1503086431292911807290531 : Int) = (168829706826828880512788 : Int) * 9 * 167009603476990200810059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH5)) = N3.frac (168829706826828880512788) (1503086431292911807290531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1503086431292911807290531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1503086431292911807290531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (168829706826828880512788 : Int) * 1503086431292911807290531 = (168829706826828880512788 : Int) * 1503086431292911807290531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH5)) = q11EdgeS000G022082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 4 1 q11EdgeS000G022082P03LogH5 q11EdgeS000G022082P03LogH4 q11EdgeS000G022082P03LogH5_exact hBridge32
theorem q11EdgeS000G022082P03LogH3_exact : hsum (q11EdgeS000G022082P03LogY ^ 2) 3 3 = q11EdgeS000G022082P03LogH3 := by
  have hBridge1 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt2 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge6 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge8 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogH3 = N3.frac (23059898571594357407029486970411654493479930735) (159746280197555848584381389700398890771556523573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P03LogH4 = N3.frac (168829706826828880512788) (1503086431292911807290531) := rfl
  have hInt19 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1503086431292911807290531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22820897171079406940625912814342698681650931939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202233705537631078081 : Int) * (168829706826828880512788 : Int) * (22820897171079406940625912814342698681650931939 : Int) = (34143057216421495200510593724136544546999828 : Int) * 15182691225180927346369 * 1503086431292911807290531 := rfl
  have hBridge23 : ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH4) = N3.frac (34143057216421495200510593724136544546999828) (22820897171079406940625912814342698681650931939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22820897171079406940625912814342698681650931939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159746280197555848584381389700398890771556523573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22820897171079406940625912814342698681650931939 + (34143057216421495200510593724136544546999828 : Int) * 7) * (159746280197555848584381389700398890771556523573 : Int) = (23059898571594357407029486970411654493479930735 : Int) * 7 * 22820897171079406940625912814342698681650931939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH4)) = N3.frac (23059898571594357407029486970411654493479930735) (159746280197555848584381389700398890771556523573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159746280197555848584381389700398890771556523573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159746280197555848584381389700398890771556523573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23059898571594357407029486970411654493479930735 : Int) * 159746280197555848584381389700398890771556523573 = (23059898571594357407029486970411654493479930735 : Int) * 159746280197555848584381389700398890771556523573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH4)) = q11EdgeS000G022082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 3 2 q11EdgeS000G022082P03LogH4 q11EdgeS000G022082P03LogH3 q11EdgeS000G022082P03LogH4_exact hBridge32
theorem q11EdgeS000G022082P03LogH2_exact : hsum (q11EdgeS000G022082P03LogY ^ 2) 2 4 = q11EdgeS000G022082P03LogH2 := by
  have hBridge1 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt2 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge6 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge8 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogH2 = N3.frac (2448695890298002183242991272871766033290241874738276183325729968054112) (12126892233053624596589892551107998539674831746456907758593768422282185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P03LogH3 = N3.frac (23059898571594357407029486970411654493479930735) (159746280197555848584381389700398890771556523573) := rfl
  have hInt19 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159746280197555848584381389700398890771556523573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2425378446610724919317978510221599707934966349291381551718753684456437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202233705537631078081 : Int) * (23059898571594357407029486970411654493479930735 : Int) * (2425378446610724919317978510221599707934966349291381551718753684456437 : Int) = (4663488737455452785002552530033265071055105089378926321395256719535 : Int) * 15182691225180927346369 * 159746280197555848584381389700398890771556523573 := rfl
  have hBridge23 : ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH3) = N3.frac (4663488737455452785002552530033265071055105089378926321395256719535) (2425378446610724919317978510221599707934966349291381551718753684456437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2425378446610724919317978510221599707934966349291381551718753684456437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12126892233053624596589892551107998539674831746456907758593768422282185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2425378446610724919317978510221599707934966349291381551718753684456437 + (4663488737455452785002552530033265071055105089378926321395256719535 : Int) * 5) * (12126892233053624596589892551107998539674831746456907758593768422282185 : Int) = (2448695890298002183242991272871766033290241874738276183325729968054112 : Int) * 5 * 2425378446610724919317978510221599707934966349291381551718753684456437 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH3)) = N3.frac (2448695890298002183242991272871766033290241874738276183325729968054112) (12126892233053624596589892551107998539674831746456907758593768422282185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12126892233053624596589892551107998539674831746456907758593768422282185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12126892233053624596589892551107998539674831746456907758593768422282185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2448695890298002183242991272871766033290241874738276183325729968054112 : Int) * 12126892233053624596589892551107998539674831746456907758593768422282185 = (2448695890298002183242991272871766033290241874738276183325729968054112 : Int) * 12126892233053624596589892551107998539674831746456907758593768422282185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH3)) = q11EdgeS000G022082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 2 3 q11EdgeS000G022082P03LogH3 q11EdgeS000G022082P03LogH2 q11EdgeS000G022082P03LogH3_exact hBridge32
theorem q11EdgeS000G022082P03LogH1_exact : hsum (q11EdgeS000G022082P03LogY ^ 2) 1 5 = q11EdgeS000G022082P03LogH1 := by
  have hBridge1 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt2 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge6 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge8 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogH1 = N3.frac (61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827) (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P03LogH2 = N3.frac (2448695890298002183242991272871766033290241874738276183325729968054112) (12126892233053624596589892551107998539674831746456907758593768422282185) := rfl
  have hInt19 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12126892233053624596589892551107998539674831746456907758593768422282185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202233705537631078081 : Int) * (2448695890298002183242991272871766033290241874738276183325729968054112 : Int) * (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) = (495208843629733547008748062532944345626760976018697172560011577426052908956181924305119072 : Int) * 15182691225180927346369 * 12126892233053624596589892551107998539674831746456907758593768422282185 := rfl
  have hBridge23 : ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH2) = N3.frac (495208843629733547008748062532944345626760976018697172560011577426052908956181924305119072) (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 + (495208843629733547008748062532944345626760976018697172560011577426052908956181924305119072 : Int) * 3) * (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) = (61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827 : Int) * 3 * 184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH2)) = N3.frac (61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827) (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827 : Int) * 184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 = (61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827 : Int) * 184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH2)) = q11EdgeS000G022082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 1 4 q11EdgeS000G022082P03LogH2 q11EdgeS000G022082P03LogH1 q11EdgeS000G022082P03LogH2_exact hBridge32
theorem q11EdgeS000G022082P03LogH0_exact : hsum (q11EdgeS000G022082P03LogY ^ 2) 0 6 = q11EdgeS000G022082P03LogH0 := by
  have hBridge1 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt2 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge6 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge8 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G022082P03LogH0 = N3.frac (2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772) (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G022082P03LogH1 = N3.frac (61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827) (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265) := rfl
  have hInt19 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (202233705537631078081 : Int) * (61868162275462402729848333251645741292784325041617634752246355678505253858632798105289497827 : Int) * (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) = (12511827711770239075306448193985972412814523977822668807626351745643405889735012865989011657196065900337116829987 : Int) * 15182691225180927346369 * 184118860295498007548518755567338390841472692196796812739059032303237602849029848542953136265 := rfl
  have hBridge23 : ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH1) = N3.frac (12511827711770239075306448193985972412814523977822668807626351745643405889735012865989011657196065900337116829987) (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 + (12511827711770239075306448193985972412814523977822668807626351745643405889735012865989011657196065900337116829987 : Int) * 1) * (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) = (2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772 : Int) * 1 * 2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH1)) = N3.frac (2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772) (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772 : Int) * 2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 = (2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772 : Int) * 2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G022082P03LogY ^ 2) * q11EdgeS000G022082P03LogH1)) = q11EdgeS000G022082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 0 5 q11EdgeS000G022082P03LogH1 q11EdgeS000G022082P03LogH0 q11EdgeS000G022082P03LogH1_exact hBridge32
theorem q11EdgeS000G022082P03LogP0_exact : (q11EdgeS000G022082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P03LogP0 := by
  have hBridge1 : q11EdgeS000G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G022082P03LogP1_exact : (q11EdgeS000G022082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P03LogP1 := by
  have hBridge1 : q11EdgeS000G022082P03LogP1 = N3.frac (202233705537631078081) (15182691225180927346369) := rfl
  have hBridge2 : q11EdgeS000G022082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt4 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge8 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge10 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (202233705537631078081 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 1 * 15182691225180927346369 := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogP0 * (q11EdgeS000G022082P03LogY ^ 2)) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202233705537631078081 : Int) * 15182691225180927346369 = (202233705537631078081 : Int) * 15182691225180927346369 := rfl
  have hBridge19 : (q11EdgeS000G022082P03LogP0 * (q11EdgeS000G022082P03LogY ^ 2)) = q11EdgeS000G022082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 0 q11EdgeS000G022082P03LogP0 q11EdgeS000G022082P03LogP1 q11EdgeS000G022082P03LogP0_exact hBridge19
theorem q11EdgeS000G022082P03LogP2_exact : (q11EdgeS000G022082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P03LogP2 := by
  have hBridge1 : q11EdgeS000G022082P03LogP2 = N3.frac (40898471655481274975977016328538318642561) (230514112839185928693191038528714128097484161) := rfl
  have hBridge2 : q11EdgeS000G022082P03LogP1 = N3.frac (202233705537631078081) (15182691225180927346369) := rfl
  have hBridge3 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt4 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge8 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge10 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge9.trans hBridge8
  have hInt11 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230514112839185928693191038528714128097484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202233705537631078081 : Int) * (202233705537631078081 : Int) * (230514112839185928693191038528714128097484161 : Int) = (40898471655481274975977016328538318642561 : Int) * 15182691225180927346369 * 15182691225180927346369 := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogP1 * (q11EdgeS000G022082P03LogY ^ 2)) = N3.frac (40898471655481274975977016328538318642561) (230514112839185928693191038528714128097484161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230514112839185928693191038528714128097484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230514112839185928693191038528714128097484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40898471655481274975977016328538318642561 : Int) * 230514112839185928693191038528714128097484161 = (40898471655481274975977016328538318642561 : Int) * 230514112839185928693191038528714128097484161 := rfl
  have hBridge19 : (q11EdgeS000G022082P03LogP1 * (q11EdgeS000G022082P03LogY ^ 2)) = q11EdgeS000G022082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 1 q11EdgeS000G022082P03LogP1 q11EdgeS000G022082P03LogP2 q11EdgeS000G022082P03LogP1_exact hBridge19
theorem q11EdgeS000G022082P03LogP3_exact : (q11EdgeS000G022082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P03LogP3 := by
  have hBridge1 : q11EdgeS000G022082P03LogP3 = N3.frac (8271049473713751204517236685208732078545478457224170920805441) (3499824598283874342450185440435208813758970200997664576794738361409) := rfl
  have hBridge2 : q11EdgeS000G022082P03LogP2 = N3.frac (40898471655481274975977016328538318642561) (230514112839185928693191038528714128097484161) := rfl
  have hBridge3 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt4 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge8 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge10 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge9.trans hBridge8
  have hInt11 : (230514112839185928693191038528714128097484161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3499824598283874342450185440435208813758970200997664576794738361409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40898471655481274975977016328538318642561 : Int) * (202233705537631078081 : Int) * (3499824598283874342450185440435208813758970200997664576794738361409 : Int) = (8271049473713751204517236685208732078545478457224170920805441 : Int) * 230514112839185928693191038528714128097484161 * 15182691225180927346369 := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogP2 * (q11EdgeS000G022082P03LogY ^ 2)) = N3.frac (8271049473713751204517236685208732078545478457224170920805441) (3499824598283874342450185440435208813758970200997664576794738361409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3499824598283874342450185440435208813758970200997664576794738361409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3499824598283874342450185440435208813758970200997664576794738361409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8271049473713751204517236685208732078545478457224170920805441 : Int) * 3499824598283874342450185440435208813758970200997664576794738361409 = (8271049473713751204517236685208732078545478457224170920805441 : Int) * 3499824598283874342450185440435208813758970200997664576794738361409 := rfl
  have hBridge19 : (q11EdgeS000G022082P03LogP2 * (q11EdgeS000G022082P03LogY ^ 2)) = q11EdgeS000G022082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 2 q11EdgeS000G022082P03LogP2 q11EdgeS000G022082P03LogP3 q11EdgeS000G022082P03LogP2_exact hBridge19
theorem q11EdgeS000G022082P03LogP4_exact : (q11EdgeS000G022082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P03LogP4 := by
  have hBridge1 : q11EdgeS000G022082P03LogP4 = N3.frac (1672684983754205260951745242090894862812416573305621654213137572432944717680638721) (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921) := rfl
  have hBridge2 : q11EdgeS000G022082P03LogP3 = N3.frac (8271049473713751204517236685208732078545478457224170920805441) (3499824598283874342450185440435208813758970200997664576794738361409) := rfl
  have hBridge3 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt4 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge8 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge10 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge9.trans hBridge8
  have hInt11 : (3499824598283874342450185440435208813758970200997664576794738361409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8271049473713751204517236685208732078545478457224170920805441 : Int) * (202233705537631078081 : Int) * (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 : Int) = (1672684983754205260951745242090894862812416573305621654213137572432944717680638721 : Int) * 3499824598283874342450185440435208813758970200997664576794738361409 * 15182691225180927346369 := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogP3 * (q11EdgeS000G022082P03LogY ^ 2)) = N3.frac (1672684983754205260951745242090894862812416573305621654213137572432944717680638721) (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1672684983754205260951745242090894862812416573305621654213137572432944717680638721 : Int) * 53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 = (1672684983754205260951745242090894862812416573305621654213137572432944717680638721 : Int) * 53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 := rfl
  have hBridge19 : (q11EdgeS000G022082P03LogP3 * (q11EdgeS000G022082P03LogY ^ 2)) = q11EdgeS000G022082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 3 q11EdgeS000G022082P03LogP3 q11EdgeS000G022082P03LogP4 q11EdgeS000G022082P03LogP3_exact hBridge19
theorem q11EdgeS000G022082P03LogP5_exact : (q11EdgeS000G022082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P03LogP5 := by
  have hBridge1 : q11EdgeS000G022082P03LogP5 = N3.frac (338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401) (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849) := rfl
  have hBridge2 : q11EdgeS000G022082P03LogP4 = N3.frac (1672684983754205260951745242090894862812416573305621654213137572432944717680638721) (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921) := rfl
  have hBridge3 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt4 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge8 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge10 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge9.trans hBridge8
  have hInt11 : (53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1672684983754205260951745242090894862812416573305621654213137572432944717680638721 : Int) * (202233705537631078081 : Int) * (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 : Int) = (338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401 : Int) * 53136756218036943015445528302262161859010877978873539030031466754181126363356377645873921 * 15182691225180927346369 := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogP4 * (q11EdgeS000G022082P03LogY ^ 2)) = N3.frac (338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401) (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401 : Int) * 806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 = (338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401 : Int) * 806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 := rfl
  have hBridge19 : (q11EdgeS000G022082P03LogP4 * (q11EdgeS000G022082P03LogY ^ 2)) = q11EdgeS000G022082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 4 q11EdgeS000G022082P03LogP4 q11EdgeS000G022082P03LogP5 q11EdgeS000G022082P03LogP4_exact hBridge19
theorem q11EdgeS000G022082P03LogP6_exact : (q11EdgeS000G022082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P03LogP6 := by
  have hBridge1 : q11EdgeS000G022082P03LogP6 = N3.frac (68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481) (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281) := rfl
  have hBridge2 : q11EdgeS000G022082P03LogP5 = N3.frac (338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401) (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849) := rfl
  have hBridge3 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hInt4 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge8 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge10 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge9.trans hBridge8
  have hInt11 : (806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338273282461765170358436611687012341495811867310864082438924806800328023137425869962407282431902974401 : Int) * (202233705537631078081 : Int) * (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 : Int) = (68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481 : Int) * 806758962366167573743615746494438300922329722954297018479776209223120362775949873260301674510763424728471142849 * 15182691225180927346369 := rfl
  have hBridge15 : (q11EdgeS000G022082P03LogP5 * (q11EdgeS000G022082P03LogY ^ 2)) = N3.frac (68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481) (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481 : Int) * 12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 = (68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481 : Int) * 12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 := rfl
  have hBridge19 : (q11EdgeS000G022082P03LogP5 * (q11EdgeS000G022082P03LogY ^ 2)) = q11EdgeS000G022082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03LogY ^ 2) 5 q11EdgeS000G022082P03LogP5 q11EdgeS000G022082P03LogP6 q11EdgeS000G022082P03LogP5_exact hBridge19
def q11EdgeS000G022082P03LogPositive : QI := ⟨((634658162363 : Rat) / 549755813888), ((1269316324731 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P03LogPositive_exact : logPos q11EdgeS000G022082P03LogArgument q11EdgeS000G022082P03LogK = q11EdgeS000G022082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G022082P03LogArgument q11EdgeS000G022082P03LogK q11EdgeS000G022082P03LogDown q11EdgeS000G022082P03LogUp q11EdgeS000G022082P03LogY q11EdgeS000G022082P03LogH0 q11EdgeS000G022082P03LogP6 q11EdgeS000G022082P03LogPositive
    q11EdgeS000G022082P03LogDown_exact q11EdgeS000G022082P03LogUp_exact q11EdgeS000G022082P03LogY_exact q11EdgeS000G022082P03LogH0_exact q11EdgeS000G022082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P03LogDown = N3.frac (54498586977) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G022082P03LogUp = N3.frac (871977391633) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G022082P03LogY = N3.frac (-14220889759) (123218063713) := rfl
  have hBridge7 : q11EdgeS000G022082P03LogH0 = N3.frac (2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772) (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785) := rfl
  have hBridge8 : q11EdgeS000G022082P03LogP6 = N3.frac (68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481) (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (54498586977 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54498586976 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G022082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (123218063713 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123218063712 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-14220889759 : Int) * 1 < (0 : Int) * 123218063713 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14220889758 rfl
  have hBridge16 : q11EdgeS000G022082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G022082P03LogY) = N3.frac (14220889759) (123218063713) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-14220889759) (123218063713))
  have hInt18 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-14220889759 : Int) * (2807931632310540882096935009797214685108687014014461837840050916703755462908401323712934313836991332584489626801772 : Int) * (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 : Int) = (-39931286193897124337963129526113774982186536959534549827635898761390998099314388739451311439484162036922531536027051357852948 : Int) * 123218063713 * 2795419804598770643021628561603228712695872490036639169032424564958112057018666310846945302179795266684152509971785 := rfl
  have hBridge22 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0) = N3.frac (-39931286193897124337963129526113774982186536959534549827635898761390998099314388739451311439484162036922531536027051357852948) (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-39931286193897124337963129526113774982186536959534549827635898761390998099314388739451311439484162036922531536027051357852948 : Int) * (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 : Int) = (-79862572387794248675926259052227549964373073919069099655271797522781996198628777478902622878968324073845063072054102715705896 : Int) * 1 * 344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) = N3.frac (-79862572387794248675926259052227549964373073919069099655271797522781996198628777478902622878968324073845063072054102715705896) (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1509269995656317039057476051744931627245667629468869034219263272936979824068639756065470838542210950405203322087500127812184253153219343802448353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14220889759 : Int) * (68410259396620520777460252191173706936412485213589896511742778900939535052962353029155617932293490909503833300600175204481 : Int) * (1509269995656317039057476051744931627245667629468869034219263272936979824068639756065470838542210950405203322087500127812184253153219343802448353 : Int) = (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079 : Int) * 123218063713 * 12248772218752882416977053830494740418885806627257960620467936998355028063064948092067985591509722269037546420963698558263062300465281 := rfl
  have hBridge32 : ((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) = N3.frac (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079) (1509269995656317039057476051744931627245667629468869034219263272936979824068639756065470838542210950405203322087500127812184253153219343802448353) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (123218063713 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-14220889759 : Int) * (-14220889759 : Int) * (15182691225180927346369 : Int) = (202233705537631078081 : Int) * 123218063713 * 123218063713 := rfl
  have hBridge37 : (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) = N3.frac (202233705537631078081) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G022082P03LogY ^ 2) = (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogY) := pow_two q11EdgeS000G022082P03LogY
  have hBridge39 : (q11EdgeS000G022082P03LogY ^ 2) = N3.frac (202233705537631078081) (15182691225180927346369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 15182691225180927346369 - (202233705537631078081 : Int) * 1) * (15182691225180927346369 : Int) = (14980457519643296268288 : Int) * 1 * 15182691225180927346369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2)) = N3.frac (14980457519643296268288) (15182691225180927346369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1509269995656317039057476051744931627245667629468869034219263272936979824068639756065470838542210950405203322087500127812184253153219343802448353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15182691225180927346369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1489166493625523148426397919837174826072596215947705052958874501986260178477156211459706017892432308023804709752721602330791114386870739251757056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14980457519643296268288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079 : Int) * 15182691225180927346369 * (1489166493625523148426397919837174826072596215947705052958874501986260178477156211459706017892432308023804709752721602330791114386870739251757056 : Int) = (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079 : Int) * 1509269995656317039057476051744931627245667629468869034219263272936979824068639756065470838542210950405203322087500127812184253153219343802448353 * (14980457519643296268288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))) = N3.frac (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079) (1489166493625523148426397919837174826072596215947705052958874501986260178477156211459706017892432308023804709752721602330791114386870739251757056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1489166493625523148426397919837174826072596215947705052958874501986260178477156211459706017892432308023804709752721602330791114386870739251757056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079 : Int) * (744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 : Int) = (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079 : Int) * 1 * 1489166493625523148426397919837174826072596215947705052958874501986260178477156211459706017892432308023804709752721602330791114386870739251757056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2)))) = N3.frac (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079) (744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G022082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G022082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G022082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G022082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871977391633 : Int) * 68719476736 - (54498586977 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS000G022082P03LogUp - q11EdgeS000G022082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871977391632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (54498586977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (871977391632 : Int) = (1 : Int) * 1099511627776 * (54498586977 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G022082P03LogUp - q11EdgeS000G022082P03LogDown) / q11EdgeS000G022082P03LogDown) = N3.frac (1) (871977391632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-79862572387794248675926259052227549964373073919069099655271797522781996198628777478902622878968324073845063072054102715705896 : Int) * 744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 - (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079 : Int) * 344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705) * (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 : Int) = (-66465437392862850814612372003520596689806824716031171086049724286904242910489747444292128295725874624869356570468185035845357871583922771129070751 : Int) * 344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 * 744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) = N3.frac (-66465437392862850814612372003520596689806824716031171086049724286904242910489747444292128295725874624869356570468185035845357871583922771129070751) (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G022082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-66465437392862850814612372003520596689806824716031171086049724286904242910489747444292128295725874624869356570468185035845357871583922771129070751 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280) * (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 : Int) = (31560517486274007592731716362554577956912628353855864927650591968486373471373078328528370888158119957433497129810476638629827927752818819359791355182754901541777 : Int) * 286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) + ((q11EdgeS000G022082P03LogK : Rat) * L2.lo)) = N3.frac (31560517486274007592731716362554577956912628353855864927650591968486373471373078328528370888158119957433497129810476638629827927752818819359791355182754901541777) (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (31851616669212578452453511063184017113219419063325913632731482403595009372983618967332600938254802143842489625266545383186365502163624145107025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-79862572387794248675926259052227549964373073919069099655271797522781996198628777478902622878968324073845063072054102715705896 : Int) * 744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 + (972854757263934283133431218415019479162095575173679486929712707714572309512893848804861755470669260257322658755748200119009583810079 : Int) * 344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705) * (31851616669212578452453511063184017113219419063325913632731482403595009372983618967332600938254802143842489625266545383186365502163624145107025920 : Int) = (-7385048599123750294613238067278650516847473301897373054796221231329818236172169640663022225794014563684104582230005176511492417499142821288367769 : Int) * 344446215587633331493313006940647180947470988469458562834228666607874958617919514320225569235416050951583730221112271962337705 * 744583246812761574213198959918587413036298107973852526479437250993130089238578105729853008946216154011902354876360801165395557193435369625878528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) = N3.frac (-7385048599123750294613238067278650516847473301897373054796221231329818236172169640663022225794014563684104582230005176511492417499142821288367769) (31851616669212578452453511063184017113219419063325913632731482403595009372983618967332600938254802143842489625266545383186365502163624145107025920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31851616669212578452453511063184017113219419063325913632731482403595009372983618967332600938254802143842489625266545383186365502163624145107025920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871977391632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7385048599123750294613238067278650516847473301897373054796221231329818236172169640663022225794014563684104582230005176511492417499142821288367769 : Int) * 871977391632 + (1 : Int) * 31851616669212578452453511063184017113219419063325913632731482403595009372983618967332600938254802143842489625266545383186365502163624145107025920) * (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 : Int) = (-66465437391785000377923620254218231049960259571466583673302631610368325638334746720784684993576003852888253314783263966224461967087285794554710881 : Int) * 31851616669212578452453511063184017113219419063325913632731482403595009372983618967332600938254802143842489625266545383186365502163624145107025920 * 871977391632 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) + ((q11EdgeS000G022082P03LogUp - q11EdgeS000G022082P03LogDown) / q11EdgeS000G022082P03LogDown)) = N3.frac (-66465437391785000377923620254218231049960259571466583673302631610368325638334746720784684993576003852888253314783263966224461967087285794554710881) (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G022082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-66465437391785000377923620254218231049960259571466583673302631610368325638334746720784684993576003852888253314783263966224461967087285794554710881 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280) * (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 : Int) = (31560517486376799420626125623242233601519288085120160479025508256831308289406694147197895411975523361039252942700863936089436074205859399486717247920996596431983 : Int) * 286664550022913206072081599568656154018974771569933222694583341632355084356852570705993408444293219294582406627398908448677289519472617305963233280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) + ((q11EdgeS000G022082P03LogUp - q11EdgeS000G022082P03LogDown) / q11EdgeS000G022082P03LogDown)) + ((q11EdgeS000G022082P03LogK : Rat) * L2.hi)) = N3.frac (31560517486376799420626125623242233601519288085120160479025508256831308289406694147197895411975523361039252942700863936089436074205859399486717247920996596431983) (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269316324726 : Int) * 27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 ≤ (31560517486274007592731716362554577956912628353855864927650591968486373471373078328528370888158119957433497129810476638629827927752818819359791355182754901541777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13404660749210979635552712875552019942218468440741625917805395548833274641466323656509029821037031718768767336094076260659173920463630030195815758241841337597952 rfl
  have hInt115 : (31560517486274007592731716362554577956912628353855864927650591968486373471373078328528370888158119957433497129810476638629827927752818819359791355182754901541777 : Int) * 1099511627776 < ((1269316324726 : Int)+1) * 27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13933801128889721321944082737608700312581829446100455409116386146757229466662469173576095953755946500700532612350186095972800253985586555532184241758158662402047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) + ((q11EdgeS000G022082P03LogK : Rat) * L2.lo))) = N3.frac (1269316324726) 1099511627776 := root129_rdn_cert (1269316324726 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269316324731 : Int)-1) * 27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 < (31560517486376799420626125623242233601519288085120160479025508256831308289406694147197895411975523361039252942700863936089436074205859399486717247920996596431983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17071623247060544674178513333732135295573597055562943663993727507230546481302912122593024418072400434775388435204289551824126222606408698829919591085381997559807 rfl
  have hInt119 : (31560517486376799420626125623242233601519288085120160479025508256831308289406694147197895411975523361039252942700863936089436074205859399486717247920996596431983 : Int) * 1099511627776 ≤ (1269316324731 : Int) * 27338461878100700957496795613160720254800297886842081326921781695590504108128792830085125774792978219469299948444262356631974174449216585728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10266838631040156283318282279428584959226700831279137662928054188359957626825880707492101356720577784693911513239972804807847951842807886898080408914618002440192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) + ((q11EdgeS000G022082P03LogUp - q11EdgeS000G022082P03LogDown) / q11EdgeS000G022082P03LogDown)) + ((q11EdgeS000G022082P03LogK : Rat) * L2.hi))) = N3.frac (1269316324731) 1099511627776 := root129_rup_cert (1269316324731 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G022082P03LogPositive.lo = N3.frac (634658162363) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G022082P03LogPositive.hi = N3.frac (1269316324731) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269316324726 : Int) * 549755813888 = (634658162363 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) + ((q11EdgeS000G022082P03LogK : Rat) * L2.lo))) = q11EdgeS000G022082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269316324731 : Int) * 1099511627776 = (1269316324731 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G022082P03LogY * q11EdgeS000G022082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G022082P03LogY) * q11EdgeS000G022082P03LogP6) / ((1 : Rat) - (q11EdgeS000G022082P03LogY ^ 2))))) + ((q11EdgeS000G022082P03LogUp - q11EdgeS000G022082P03LogDown) / q11EdgeS000G022082P03LogDown)) + ((q11EdgeS000G022082P03LogK : Rat) * L2.hi))) = q11EdgeS000G022082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G022082P03LogValue : QI := ⟨((634658162363 : Rat) / 549755813888), ((1269316324731 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G022082P03LogValue_exact : logI q11EdgeS000G022082P03LogArgument = q11EdgeS000G022082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G022082P03LogArgument q11EdgeS000G022082P03LogK q11EdgeS000G022082P03LogPositive q11EdgeS000G022082P03LogValue q11EdgeS000G022082P03LogK_exact q11EdgeS000G022082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P03LogArgument = N3.frac (4959570935655425227122673903453452476963841) (1563430991692504235235291244546918876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563430991692504235235291244546918876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563430991692504235235291244546918876562499 rfl
  have hInt7 : (0 : Int) * 1563430991692504235235291244546918876562500 < (4959570935655425227122673903453452476963841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4959570935655425227122673903453452476963840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G022082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P03LogPositive.lo = N3.frac (634658162363) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G022082P03LogPositive.hi = N3.frac (1269316324731) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G022082P03LogValue.lo = N3.frac (634658162363) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G022082P03LogValue.hi = N3.frac (1269316324731) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634658162363 : Int) * 549755813888 = (634658162363 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G022082P03LogPositive.lo = q11EdgeS000G022082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269316324731 : Int) * 1099511627776 = (1269316324731 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G022082P03LogPositive.hi = q11EdgeS000G022082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G022082P03AtanMagnitude : Rat := ((742153787028284939093 : Rat) / 16467959637500000000)
def q11EdgeS000G022082P03AtanReduced : Rat := ((16467959637500000000 : Rat) / 742153787028284939093)
def q11EdgeS000G022082P03AtanRatio : Rat := ((16467959637500000000 : Rat) / 742153787028284939093)
def q11EdgeS000G022082P03AtanDown : Rat := ((24397521677 : Rat) / 1099511627776)
def q11EdgeS000G022082P03AtanUp : Rat := ((12198760839 : Rat) / 549755813888)
def q11EdgeS000G022082P03AtanIndex : Nat := 0
theorem q11EdgeS000G022082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G022082P03AtanArgument = q11EdgeS000G022082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G022082P03AtanArgument = N3.frac (742153787028284939093) (16467959637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16467959637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16467959637499999999 rfl
  have hInt5 : (0 : Int) * 16467959637500000000 ≤ (742153787028284939093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742153787028284939093 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G022082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G022082P03AtanMagnitude = N3.frac (742153787028284939093) (16467959637500000000) := rfl
  have hInt8 : (16467959637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16467959637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742153787028284939093 : Int) * 16467959637500000000 = (742153787028284939093 : Int) * 16467959637500000000 := rfl
  have hBridge11 : q11EdgeS000G022082P03AtanArgument = q11EdgeS000G022082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G022082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G022082P03AtanMagnitude = q11EdgeS000G022082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G022082P03AtanMagnitude = N3.frac (742153787028284939093) (16467959637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (16467959637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16467959637499999999 rfl
  have hInt5 : (1 : Int) * 16467959637500000000 < (742153787028284939093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725685827390784939092 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (16467959637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 16467959637500000000 * (742153787028284939093 : Int) = (16467959637500000000 : Int) * 1 * (742153787028284939093 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G022082P03AtanMagnitude) = N3.frac (16467959637500000000) (742153787028284939093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G022082P03AtanReduced = N3.frac (16467959637500000000) (742153787028284939093) := rfl
  have hInt14 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (16467959637500000000 : Int) * 742153787028284939093 = (16467959637500000000 : Int) * 742153787028284939093 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G022082P03AtanMagnitude) = q11EdgeS000G022082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G022082P03AtanIndex_exact : atIdx q11EdgeS000G022082P03AtanReduced = q11EdgeS000G022082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G022082P03AtanReduced = N3.frac (16467959637500000000) (742153787028284939093) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (742153787028284939093 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 742153787028284939092 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (16467959637500000000 : Int) * 8 < (1 : Int) * 742153787028284939093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 610410109928284939092 rfl
  have hBridge13 : q11EdgeS000G022082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G022082P03AtanIndex]
theorem q11EdgeS000G022082P03AtanRatio_exact : (q11EdgeS000G022082P03AtanReduced - (q11EdgeS000G022082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G022082P03AtanReduced * ((q11EdgeS000G022082P03AtanIndex : Rat) / 4)) = q11EdgeS000G022082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G022082P03AtanReduced = N3.frac (16467959637500000000) (742153787028284939093) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G022082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G022082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G022082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((16467959637500000000 : Int) * 1 - (0 : Int) * 742153787028284939093) * (742153787028284939093 : Int) = (16467959637500000000 : Int) * 742153787028284939093 * 1 := rfl
  have hBridge16 : (q11EdgeS000G022082P03AtanReduced - ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (16467959637500000000) (742153787028284939093) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16467959637500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 742153787028284939093 * 1 := rfl
  have hBridge22 : (q11EdgeS000G022082P03AtanReduced * ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G022082P03AtanReduced * ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (16467959637500000000 : Int) * 1 * (742153787028284939093 : Int) = (16467959637500000000 : Int) * 742153787028284939093 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P03AtanReduced - ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P03AtanReduced * ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (16467959637500000000) (742153787028284939093) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G022082P03AtanRatio = N3.frac (16467959637500000000) (742153787028284939093) := rfl
  have hInt35 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (742153787028284939093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (16467959637500000000 : Int) * 742153787028284939093 = (16467959637500000000 : Int) * 742153787028284939093 := rfl
  have hBridge38 : ((q11EdgeS000G022082P03AtanReduced - ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G022082P03AtanReduced * ((q11EdgeS000G022082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G022082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G022082P03AtanDown_exact : rdn q11EdgeS000G022082P03AtanRatio = q11EdgeS000G022082P03AtanDown := by
  have hBridge1 : q11EdgeS000G022082P03AtanRatio = N3.frac (16467959637500000000) (742153787028284939093) := rfl
  have hInt2 : 0 < (742153787028284939093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24397521677 : Int) * 742153787028284939093 ≤ (16467959637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 486868677545907781039 rfl
  have hInt4 : (16467959637500000000 : Int) * 1099511627776 < ((24397521677 : Int)+1) * 742153787028284939093 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255285109482377158053 rfl
  have hBridge5 : (rdn q11EdgeS000G022082P03AtanRatio) = N3.frac (24397521677) 1099511627776 := root129_rdn_cert (24397521677 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24397521677 : Int) * 1099511627776 = (24397521677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G022082P03AtanRatio) = q11EdgeS000G022082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G022082P03AtanUp_exact : rup q11EdgeS000G022082P03AtanRatio = q11EdgeS000G022082P03AtanUp := by
  have hBridge1 : q11EdgeS000G022082P03AtanRatio = N3.frac (16467959637500000000) (742153787028284939093) := rfl
  have hInt2 : 0 < (742153787028284939093 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24397521678 : Int)-1) * 742153787028284939093 < (16467959637500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486868677545907781038 rfl
  have hInt4 : (16467959637500000000 : Int) * 1099511627776 ≤ (24397521678 : Int) * 742153787028284939093 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255285109482377158054 rfl
  have hBridge5 : (rup q11EdgeS000G022082P03AtanRatio) = N3.frac (24397521678) 1099511627776 := root129_rup_cert (24397521678 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G022082P03AtanUp = N3.frac (12198760839) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24397521678 : Int) * 549755813888 = (12198760839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G022082P03AtanRatio) = q11EdgeS000G022082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G022082P03AtanH0 : Rat := ((8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G022082P03AtanH1 : Rat := ((2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G022082P03AtanH2 : Rat := ((1223994559014588110426877448265498151226186787815152217246374140395623992413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G022082P03AtanH3 : Rat := ((144633275227017418044643295932347268279362281601199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G022082P03AtanH4 : Rat := ((13292826864185103757736975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G022082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G022082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G022082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G022082P03AtanP1 : Rat := ((595239063979684892329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G022082P03AtanP2 : Rat := ((354309543287411404650122183711684323044241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G022082P03AtanP3 : Rat := ((210898880905468410966117378133838440066919133987017497588527289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G022082P03AtanP4 : Rat := ((125535252464534055951751047133054108123039893719644740764020904663145581269643266081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G022082P03AtanP5 : Rat := ((74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G022082P03AtanP6 : Rat := ((44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G022082P03AtanH6_exact : hsum (-q11EdgeS000G022082P03AtanDown ^ 2) 6 0 = q11EdgeS000G022082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge8 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (-595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G022082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G022082P03AtanH5_exact : hsum (-q11EdgeS000G022082P03AtanDown ^ 2) 5 1 = q11EdgeS000G022082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge8 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (-595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-595239063979684892329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH6)) = q11EdgeS000G022082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P03AtanDown ^ 2) 5 0 q11EdgeS000G022082P03AtanH6 q11EdgeS000G022082P03AtanH5 q11EdgeS000G022082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_52e7c94f8e8c556a : q11EdgeS000G022082P03AtanH4 = N3.frac (13292826864185103757736975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanH4_exact : hsum (-q11EdgeS000G022082P03AtanDown ^ 2) 4 2 = q11EdgeS000G022082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge8 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (-595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P03AtanH4 = N3.frac (13292826864185103757736975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52e7c94f8e8c556a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-595239063979684892329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-595239063979684892329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH5) = N3.frac (-595239063979684892329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-595239063979684892329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292826864185103757736975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH5)) = N3.frac (13292826864185103757736975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292826864185103757736975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292826864185103757736975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH5)) = q11EdgeS000G022082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P03AtanDown ^ 2) 4 1 q11EdgeS000G022082P03AtanH5 q11EdgeS000G022082P03AtanH4 q11EdgeS000G022082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5ad52de84de1dc51 : q11EdgeS000G022082P03AtanH3 = N3.frac (144633275227017418044643295932347268279362281601199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanH3_exact : hsum (-q11EdgeS000G022082P03AtanDown ^ 2) 3 3 = q11EdgeS000G022082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge8 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (-595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P03AtanH3 = N3.frac (144633275227017418044643295932347268279362281601199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ad52de84de1dc51
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P03AtanH4 = N3.frac (13292826864185103757736975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_52e7c94f8e8c556a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-595239063979684892329 : Int) * (13292826864185103757736975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-7912409820281551074500358080678666653577164775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH4) = N3.frac (-7912409820281551074500358080678666653577164775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-7912409820281551074500358080678666653577164775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144633275227017418044643295932347268279362281601199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH4)) = N3.frac (144633275227017418044643295932347268279362281601199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144633275227017418044643295932347268279362281601199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144633275227017418044643295932347268279362281601199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH4)) = q11EdgeS000G022082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P03AtanDown ^ 2) 3 2 q11EdgeS000G022082P03AtanH4 q11EdgeS000G022082P03AtanH3 q11EdgeS000G022082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_48197e17654979d6 : q11EdgeS000G022082P03AtanH2 = N3.frac (1223994559014588110426877448265498151226186787815152217246374140395623992413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanH2_exact : hsum (-q11EdgeS000G022082P03AtanDown ^ 2) 2 4 = q11EdgeS000G022082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge8 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (-595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P03AtanH2 = N3.frac (1223994559014588110426877448265498151226186787815152217246374140395623992413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48197e17654979d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P03AtanH3 = N3.frac (144633275227017418044643295932347268279362281601199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5ad52de84de1dc51
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-595239063979684892329 : Int) * (144633275227017418044643295932347268279362281601199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-86091375366445994869543949868876048451910543930344146379791420032302471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH3) = N3.frac (-86091375366445994869543949868876048451910543930344146379791420032302471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-86091375366445994869543949868876048451910543930344146379791420032302471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223994559014588110426877448265498151226186787815152217246374140395623992413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH3)) = N3.frac (1223994559014588110426877448265498151226186787815152217246374140395623992413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223994559014588110426877448265498151226186787815152217246374140395623992413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223994559014588110426877448265498151226186787815152217246374140395623992413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH3)) = q11EdgeS000G022082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P03AtanDown ^ 2) 2 3 q11EdgeS000G022082P03AtanH3 q11EdgeS000G022082P03AtanH2 q11EdgeS000G022082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d64d583d4c71d57c : q11EdgeS000G022082P03AtanH1 = N3.frac (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanH1_exact : hsum (-q11EdgeS000G022082P03AtanDown ^ 2) 1 5 = q11EdgeS000G022082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge8 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (-595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P03AtanH1 = N3.frac (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d64d583d4c71d57c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P03AtanH2 = N3.frac (1223994559014588110426877448265498151226186787815152217246374140395623992413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_48197e17654979d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-595239063979684892329 : Int) * (1223994559014588110426877448265498151226186787815152217246374140395623992413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-728569375624070607940923651625225089895770548731646385542033952584281341143370049488899017899877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH2) = N3.frac (-728569375624070607940923651625225089895770548731646385542033952584281341143370049488899017899877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-728569375624070607940923651625225089895770548731646385542033952584281341143370049488899017899877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH2)) = N3.frac (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH2)) = q11EdgeS000G022082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P03AtanDown ^ 2) 1 4 q11EdgeS000G022082P03AtanH2 q11EdgeS000G022082P03AtanH1 q11EdgeS000G022082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3cd31580ca57c5ea : q11EdgeS000G022082P03AtanH0 = N3.frac (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanH0_exact : hsum (-q11EdgeS000G022082P03AtanDown ^ 2) 0 6 = q11EdgeS000G022082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge8 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (-595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G022082P03AtanH0 = N3.frac (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cd31580ca57c5ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G022082P03AtanH1 = N3.frac (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d64d583d4c71d57c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-595239063979684892329 : Int) * (2466336457113027074558309146974207467276227952773202302903291023082079501935496465227032311393845403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1468059804190930487387582331231175489874827367501748363103471923272033884871510912984645596943902004176660822551326613587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH1) = N3.frac (-1468059804190930487387582331231175489874827367501748363103471923272033884871510912984645596943902004176660822551326613587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1468059804190930487387582331231175489874827367501748363103471923272033884871510912984645596943902004176660822551326613587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH1)) = N3.frac (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G022082P03AtanDown ^ 2)) * q11EdgeS000G022082P03AtanH1)) = q11EdgeS000G022082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G022082P03AtanDown ^ 2) 0 5 q11EdgeS000G022082P03AtanH1 q11EdgeS000G022082P03AtanH0 q11EdgeS000G022082P03AtanH1_exact hBridge33
theorem q11EdgeS000G022082P03AtanP0_exact : (q11EdgeS000G022082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G022082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G022082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29f3454f592357c2 : q11EdgeS000G022082P03AtanP1 = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanP1_exact : (q11EdgeS000G022082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G022082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G022082P03AtanP1 = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29f3454f592357c2
  have hBridge2 : q11EdgeS000G022082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge10 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (595239063979684892329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03AtanP0 * (q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (595239063979684892329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (595239063979684892329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P03AtanP0 * (q11EdgeS000G022082P03AtanDown ^ 2)) = q11EdgeS000G022082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03AtanDown ^ 2) 0 q11EdgeS000G022082P03AtanP0 q11EdgeS000G022082P03AtanP1 q11EdgeS000G022082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_daf3cc6bd338cdb8 : q11EdgeS000G022082P03AtanP2 = N3.frac (354309543287411404650122183711684323044241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanP2_exact : (q11EdgeS000G022082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G022082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G022082P03AtanP2 = N3.frac (354309543287411404650122183711684323044241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_daf3cc6bd338cdb8
  have hBridge2 : q11EdgeS000G022082P03AtanP1 = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29f3454f592357c2
  have hBridge3 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge10 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (595239063979684892329 : Int) * (595239063979684892329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (354309543287411404650122183711684323044241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03AtanP1 * (q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (354309543287411404650122183711684323044241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (354309543287411404650122183711684323044241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (354309543287411404650122183711684323044241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P03AtanP1 * (q11EdgeS000G022082P03AtanDown ^ 2)) = q11EdgeS000G022082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03AtanDown ^ 2) 1 q11EdgeS000G022082P03AtanP1 q11EdgeS000G022082P03AtanP2 q11EdgeS000G022082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f88f1a3d2b4c528f : q11EdgeS000G022082P03AtanP3 = N3.frac (210898880905468410966117378133838440066919133987017497588527289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanP3_exact : (q11EdgeS000G022082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G022082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G022082P03AtanP3 = N3.frac (210898880905468410966117378133838440066919133987017497588527289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f88f1a3d2b4c528f
  have hBridge2 : q11EdgeS000G022082P03AtanP2 = N3.frac (354309543287411404650122183711684323044241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_daf3cc6bd338cdb8
  have hBridge3 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge10 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (354309543287411404650122183711684323044241 : Int) * (595239063979684892329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (210898880905468410966117378133838440066919133987017497588527289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03AtanP2 * (q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (210898880905468410966117378133838440066919133987017497588527289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (210898880905468410966117378133838440066919133987017497588527289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (210898880905468410966117378133838440066919133987017497588527289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P03AtanP2 * (q11EdgeS000G022082P03AtanDown ^ 2)) = q11EdgeS000G022082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03AtanDown ^ 2) 2 q11EdgeS000G022082P03AtanP2 q11EdgeS000G022082P03AtanP3 q11EdgeS000G022082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_03d722efd59890f9 : q11EdgeS000G022082P03AtanP4 = N3.frac (125535252464534055951751047133054108123039893719644740764020904663145581269643266081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanP4_exact : (q11EdgeS000G022082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G022082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G022082P03AtanP4 = N3.frac (125535252464534055951751047133054108123039893719644740764020904663145581269643266081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03d722efd59890f9
  have hBridge2 : q11EdgeS000G022082P03AtanP3 = N3.frac (210898880905468410966117378133838440066919133987017497588527289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f88f1a3d2b4c528f
  have hBridge3 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge10 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (210898880905468410966117378133838440066919133987017497588527289 : Int) * (595239063979684892329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (125535252464534055951751047133054108123039893719644740764020904663145581269643266081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03AtanP3 * (q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (125535252464534055951751047133054108123039893719644740764020904663145581269643266081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (125535252464534055951751047133054108123039893719644740764020904663145581269643266081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (125535252464534055951751047133054108123039893719644740764020904663145581269643266081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P03AtanP3 * (q11EdgeS000G022082P03AtanDown ^ 2)) = q11EdgeS000G022082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03AtanDown ^ 2) 3 q11EdgeS000G022082P03AtanP3 q11EdgeS000G022082P03AtanP4 q11EdgeS000G022082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7ce7c6b10eb7f4a0 : q11EdgeS000G022082P03AtanP5 = N3.frac (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanP5_exact : (q11EdgeS000G022082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G022082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G022082P03AtanP5 = N3.frac (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ce7c6b10eb7f4a0
  have hBridge2 : q11EdgeS000G022082P03AtanP4 = N3.frac (125535252464534055951751047133054108123039893719644740764020904663145581269643266081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_03d722efd59890f9
  have hBridge3 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge10 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (125535252464534055951751047133054108123039893719644740764020904663145581269643266081 : Int) * (595239063979684892329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03AtanP4 * (q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P03AtanP4 * (q11EdgeS000G022082P03AtanDown ^ 2)) = q11EdgeS000G022082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03AtanDown ^ 2) 4 q11EdgeS000G022082P03AtanP4 q11EdgeS000G022082P03AtanP5 q11EdgeS000G022082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_54a01ecf8c86397d : q11EdgeS000G022082P03AtanP6 = N3.frac (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanP6_exact : (q11EdgeS000G022082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G022082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G022082P03AtanP6 = N3.frac (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_54a01ecf8c86397d
  have hBridge2 : q11EdgeS000G022082P03AtanP5 = N3.frac (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ce7c6b10eb7f4a0
  have hBridge3 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24397521677 : Int) * (24397521677 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (595239063979684892329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G022082P03AtanDown ^ 2) = (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanDown) := pow_two q11EdgeS000G022082P03AtanDown
  have hBridge10 : (q11EdgeS000G022082P03AtanDown ^ 2) = N3.frac (595239063979684892329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74723486173442682490520745000992849877018073102752382748155468571634043609551760846916704349804382792649 : Int) * (595239063979684892329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G022082P03AtanP5 * (q11EdgeS000G022082P03AtanDown ^ 2)) = N3.frac (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G022082P03AtanP5 * (q11EdgeS000G022082P03AtanDown ^ 2)) = q11EdgeS000G022082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G022082P03AtanDown ^ 2) 5 q11EdgeS000G022082P03AtanP5 q11EdgeS000G022082P03AtanP6 q11EdgeS000G022082P03AtanP5_exact hBridge19
def q11EdgeS000G022082P03AtanSeries : QI := ⟨((3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Rat) / (45045 * 2 ^ 520)), ((3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G022082P03AtanShifted : QI := ⟨((3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Rat) / (45045 * 2 ^ 520)), ((3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G022082P03AtanPositive : QI := ⟨((4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G022082P03AtanValue : QI := ⟨((851357653761 : Rat) / 549755813888), ((425678826881 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_4da5ba2954ad3098 : q11EdgeS000G022082P03AtanSeries.lo = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4648083c9b8dcc6c : q11EdgeS000G022082P03AtanSeries.hi = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanSeries_exact : atser q11EdgeS000G022082P03AtanRatio = q11EdgeS000G022082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G022082P03AtanRatio q11EdgeS000G022082P03AtanDown q11EdgeS000G022082P03AtanUp q11EdgeS000G022082P03AtanH0 q11EdgeS000G022082P03AtanP6 q11EdgeS000G022082P03AtanSeries
    q11EdgeS000G022082P03AtanDown_exact q11EdgeS000G022082P03AtanUp_exact q11EdgeS000G022082P03AtanH0_exact q11EdgeS000G022082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P03AtanDown = N3.frac (24397521677) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G022082P03AtanUp = N3.frac (12198760839) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G022082P03AtanH0 = N3.frac (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3cd31580ca57c5ea
  have hBridge7 : q11EdgeS000G022082P03AtanP6 = N3.frac (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_54a01ecf8c86397d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (24397521677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24397521677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G022082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24397521677 : Int) * (8946027767766947332670372348659204969062555744785757723595131198490071976403483228478736503518733683921227830063018737934253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (218260906387138019432942739672074355118289818152431403782282387786820520713594214565115917578169491829058222344418171934808119768302281 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanH0) = N3.frac (218260906387138019432942739672074355118289818152431403782282387786820520713594214565115917578169491829058222344418171934808119768302281) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24397521677 : Int) * (44478337967178948316140789251431667659934448197613142867286445137080283848004569413733392877489534399359346756315635897689521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1085161214711180506081107554745692715017510564300300232764718979400187461671004455466611634227308320849006837399770363467919442813246717 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanP6) = N3.frac (1085161214711180506081107554745692715017510564300300232764718979400187461671004455466611634227308320849006837399770363467919442813246717) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1085161214711180506081107554745692715017510564300300232764718979400187461671004455466611634227308320849006837399770363467919442813246717 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1085161214711180506081107554745692715017510564300300232764718979400187461671004455466611634227308320849006837399770363467919442813246717 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanP6) / (13 : Rat)) = N3.frac (1085161214711180506081107554745692715017510564300300232764718979400187461671004455466611634227308320849006837399770363467919442813246717) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((218260906387138019432942739672074355118289818152431403782282387786820520713594214565115917578169491829058222344418171934808119768302281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1085161214711180506081107554745692715017510564300300232764718979400187461671004455466611634227308320849006837399770363467919442813246717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanH0) - ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanP6) / (13 : Rat))) = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((218260906387138019432942739672074355118289818152431403782282387786820520713594214565115917578169491829058222344418171934808119768302281 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1085161214711180506081107554745692715017510564300300232764718979400187461671004455466611634227308320849006837399770363467919442813246717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3430196186870734865644398432584954488232434951924804446129619463068938565520215323594446932062443631132296076401403429905117527814522498493784042674352732511333 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanH0) + ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanP6) / (13 : Rat))) = N3.frac (3430196186870734865644398432584954488232434951924804446129619463068938565520215323594446932062443631132296076401403429905117527814522498493784042674352732511333) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12198760839 : Int) * 1099511627776 - (24397521677 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G022082P03AtanUp - q11EdgeS000G022082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3430196186870734865644398432584954488232434951924804446129619463068938565520215323594446932062443631132296076401403429905117527814522498493784042674352732511333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanH0) + ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P03AtanUp - q11EdgeS000G022082P03AtanDown)) = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G022082P03AtanSeries.lo = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4da5ba2954ad3098
  have hBridge52 : q11EdgeS000G022082P03AtanSeries.hi = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4648083c9b8dcc6c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanH0) - ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanP6) / (13 : Rat))) = q11EdgeS000G022082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanH0) + ((q11EdgeS000G022082P03AtanDown * q11EdgeS000G022082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G022082P03AtanUp - q11EdgeS000G022082P03AtanDown)) = q11EdgeS000G022082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7dc12a06941c05cd : q11EdgeS000G022082P03AtanShifted.lo = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02859355ae45897c : q11EdgeS000G022082P03AtanShifted.hi = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanShifted_exact : atanS q11EdgeS000G022082P03AtanReduced = q11EdgeS000G022082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G022082P03AtanReduced q11EdgeS000G022082P03AtanRatio q11EdgeS000G022082P03AtanIndex q11EdgeS000G022082P03AtanSeries q11EdgeS000G022082P03AtanShifted
    q11EdgeS000G022082P03AtanIndex_exact q11EdgeS000G022082P03AtanRatio_exact q11EdgeS000G022082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P03AtanSeries.lo = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4da5ba2954ad3098
  have hBridge5 : q11EdgeS000G022082P03AtanSeries.hi = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4648083c9b8dcc6c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G022082P03AtanSeries.lo) = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G022082P03AtanSeries.hi) = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G022082P03AtanShifted.lo = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dc12a06941c05cd
  have hBridge17 : q11EdgeS000G022082P03AtanShifted.hi = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02859355ae45897c
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G022082P03AtanSeries.lo) = q11EdgeS000G022082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G022082P03AtanSeries.hi) = q11EdgeS000G022082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G022082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f3caafc0214f4eea : q11EdgeS000G022082P03AtanPositive.lo = N3.frac (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21bddbb85c109ce2 : q11EdgeS000G022082P03AtanPositive.hi = N3.frac (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G022082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G022082P03AtanPositive_exact : atanP q11EdgeS000G022082P03AtanMagnitude = q11EdgeS000G022082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G022082P03AtanMagnitude q11EdgeS000G022082P03AtanReduced q11EdgeS000G022082P03AtanShifted q11EdgeS000G022082P03AtanPositive
    q11EdgeS000G022082P03AtanReduced_exact q11EdgeS000G022082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P03AtanMagnitude = N3.frac (742153787028284939093) (16467959637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16467959637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16467959637499999999 rfl
  have hInt7 : (1 : Int) * 16467959637500000000 < (742153787028284939093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725685827390784939092 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G022082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G022082P03AtanShifted.lo = N3.frac (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dc12a06941c05cd
  have hBridge24 : q11EdgeS000G022082P03AtanShifted.hi = N3.frac (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02859355ae45897c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3430196187011354029093382302647538535448468128167250049465963088559389290766540193569583274420762819544791072242297834017481289142847952558257583485974573489253 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P03AtanShifted.hi) = N3.frac (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3430196186870734865636878265367006007325292876570416795614548114858337484907155821067203632953063570255912457776208183241633910431342089874951360935656932762523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P03AtanShifted.lo) = N3.frac (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G022082P03AtanPositive.lo = N3.frac (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3caafc0214f4eea
  have hBridge46 : q11EdgeS000G022082P03AtanPositive.hi = N3.frac (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21bddbb85c109ce2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G022082P03AtanShifted.hi) = q11EdgeS000G022082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G022082P03AtanShifted.lo) = q11EdgeS000G022082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G022082P03AtanValue_exact : atanI q11EdgeS000G022082P03AtanArgument = q11EdgeS000G022082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G022082P03AtanArgument q11EdgeS000G022082P03AtanMagnitude q11EdgeS000G022082P03AtanPositive q11EdgeS000G022082P03AtanValue
    q11EdgeS000G022082P03AtanMagnitude_exact q11EdgeS000G022082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P03AtanArgument = N3.frac (742153787028284939093) (16467959637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16467959637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16467959637499999999 rfl
  have hInt7 : (0 : Int) * 16467959637500000000 ≤ (742153787028284939093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 742153787028284939093 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G022082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G022082P03AtanPositive.lo = N3.frac (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3caafc0214f4eea
  have hBridge10 : q11EdgeS000G022082P03AtanPositive.hi = N3.frac (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21bddbb85c109ce2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1702715307522 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1837813723236671165752553424524911693496009582375854071869186084517609938907845412371712330495825879143220075293302219674067530360226993367633914463422920640112748749737951232 rfl
  have hInt13 : (4566848795616351819216536964734618034139326120278312457545689188407350020597405185838463451914459380630114466147097591957579113181232308658175179759531152023558338774310061807 : Int) * 1099511627776 < ((1702715307522 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1111183875416963044942329173347072382735963236904342996976311109000196998273125894122625695680581176034013738437216648298136296061961157234109756041845917759887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G022082P03AtanPositive.lo) = N3.frac (1702715307522) 1099511627776 := root129_rdn_cert (1702715307522 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1702715307524 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1837813739606666252982966835934716435929261509528523687807557637657882338811996710217832154247817481257855787426937164856739030984242262661906911170897897145878453218101428223 rfl
  have hInt17 : (4566848795619033916922941957101065307673177258494967934068729373504823923991623981401205906885926738102696908659611281033968963026700429248557023754128314866844347471074687249 : Int) * 1099511627776 ≤ (1702715307524 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1111183859046967957711915761937267640302711309751673381037939555859924598368974596276505871928589573919378026303581703115464795437945887939836759334370941254121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G022082P03AtanPositive.hi) = N3.frac (1702715307524) 1099511627776 := root129_rup_cert (1702715307524 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G022082P03AtanValue.lo = N3.frac (851357653761) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G022082P03AtanValue.hi = N3.frac (425678826881) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702715307522 : Int) * 549755813888 = (851357653761 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G022082P03AtanPositive.lo) = q11EdgeS000G022082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702715307524 : Int) * 274877906944 = (425678826881 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G022082P03AtanPositive.hi) = q11EdgeS000G022082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G022082P03 : EV := ⟨⟨((-95057438801 : Rat) / 137438953472), ((-760459510403 : Rat) / 1099511627776)⟩, ⟨((634658162363 : Rat) / 1099511627776), ((1269316324731 : Rat) / 2199023255552)⟩, ⟨((851357653761 : Rat) / 549755813888), ((425678826881 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G022082P03AtU_exact : edge q11EdgeS000G022082P03U q11EdgeS000G022082Y = q11EdgeS000G022082P03 := by
  refine q11Edge082_exact q11EdgeS000G022082P03U q11EdgeS000G022082Y q11EdgeS000G022082P03LogArgument q11EdgeS000G022082P03AtanArgument q11EdgeS000G022082P03LogValue q11EdgeS000G022082P03AtanValue q11EdgeS000G022082P03
    q11EdgeS000G022082P03LogArgument_exact q11EdgeS000G022082P03AtanArgument_exact q11EdgeS000G022082P03LogValue_exact q11EdgeS000G022082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G022082P03U = N3.frac (2226461361084854817279) (1250372341221807511250) := rfl
  have hBridge5 : q11EdgeS000G022082Y = N3.frac (39523103130000000) (1000297872977446009) := rfl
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
  have hInt17 : 0 < (1250372341221807511250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250372341221807511249 rfl
  have hInt18 : (0 : Int) * 1250372341221807511250 ≤ (2226461361084854817279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226461361084854817279 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G022082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000297872977446009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000297872977446008 rfl
  have hInt22 : (0 : Int) * 1000297872977446009 ≤ (39523103130000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39523103130000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G022082P03LogValue.lo = N3.frac (634658162363) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G022082P03LogValue.hi = N3.frac (1269316324731) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634658162363 : Int) * (1099511627776 : Int) = (634658162363 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.lo) = N3.frac (634658162363) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269316324731 : Int) * (2199023255552 : Int) = (1269316324731 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.hi) = N3.frac (1269316324731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G022082P03AtanValue.lo = N3.frac (851357653761) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G022082P03AtanValue.hi = N3.frac (425678826881) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634658162363 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464853465413 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464853465413) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226461361084854817279 : Int) * (-464853465413 : Int) * (1374798928222877681363430932480000 : Int) = (-1034978279308439462962130061271227 : Int) * 1250372341221807511250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.lo) - (1 : Rat))) = N3.frac (-1034978279308439462962130061271227) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39523103130000000 : Int) * (851357653761 : Int) * (4296246650696492754260721664 : Int) = (262877315235240901343203125 : Int) * 1000297872977446009 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.lo) = N3.frac (262877315235240901343203125) (4296246650696492754260721664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4296246650696492754260721664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374798928222877681363430932480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1034978279308439462962130061271227 : Int) * 4296246650696492754260721664 + (262877315235240901343203125 : Int) * 1374798928222877681363430932480000) * (1374798928222877681363430932480000 : Int) = (-950857538433162374532305061271227 : Int) * 1374798928222877681363430932480000 * 4296246650696492754260721664 := rfl
  have hBridge57 : ((q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.lo)) = N3.frac (-950857538433162374532305061271227) (1374798928222877681363430932480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269316324731 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929706930821 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929706930821) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250372341221807511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226461361084854817279 : Int) * (-929706930821 : Int) * (2749597856445755362726861864960000 : Int) = (-2069956558605746619118835848456059 : Int) * 1250372341221807511250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2069956558605746619118835848456059) (2749597856445755362726861864960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000297872977446009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2148123325348246377130360832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (39523103130000000 : Int) * (425678826881 : Int) * (2148123325348246377130360832 : Int) = (131438657617774837793203125 : Int) * 1000297872977446009 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.hi) = N3.frac (131438657617774837793203125) (2148123325348246377130360832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2148123325348246377130360832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2749597856445755362726861864960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2069956558605746619118835848456059 : Int) * 2148123325348246377130360832 + (131438657617774837793203125 : Int) * 2749597856445755362726861864960000) * (2749597856445755362726861864960000 : Int) = (-1901715076854994826743535848456059 : Int) * 2749597856445755362726861864960000 * 2148123325348246377130360832 := rfl
  have hBridge77 : ((q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.hi)) = N3.frac (-1901715076854994826743535848456059) (2749597856445755362726861864960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374798928222877681363430932480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-760459510408 : Int) * 1374798928222877681363430932480000 ≤ (-950857538433162374532305061271227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85852073172808213133490649038848 rfl
  have hInt80 : (-950857538433162374532305061271227 : Int) * 1099511627776 < ((-760459510408 : Int)+1) * 1374798928222877681363430932480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288946855050069468229940283441151 rfl
  have hBridge81 : (rdn ((q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.lo))) = N3.frac (-760459510408) 1099511627776 := root129_rdn_cert (-760459510408 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2749597856445755362726861864960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-760459510403 : Int)-1) * 2749597856445755362726861864960000 < (-1901715076854994826743535848456059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1630694054382606185089275543945215 rfl
  have hInt84 : (-1901715076854994826743535848456059 : Int) * 1099511627776 ≤ (-760459510403 : Int) * 2749597856445755362726861864960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1118903802063149177637586321014784 rfl
  have hBridge85 : (rup ((q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.hi))) = N3.frac (-760459510403) 1099511627776 := root129_rup_cert (-760459510403 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G022082P03.g.lo = N3.frac (-95057438801) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-760459510408 : Int) * 137438953472 = (-95057438801 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.lo))) = q11EdgeS000G022082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G022082P03.g.hi = N3.frac (-760459510403) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-760459510403 : Int) * 1099511627776 = (-760459510403 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G022082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G022082Y * q11EdgeS000G022082P03AtanValue.hi))) = q11EdgeS000G022082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G022082P03.l.lo = N3.frac (634658162363) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634658162363 : Int) * 1099511627776 = (634658162363 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.lo) = q11EdgeS000G022082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G022082P03.l.hi = N3.frac (1269316324731) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269316324731 : Int) * 2199023255552 = (1269316324731 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G022082P03LogValue.hi) = q11EdgeS000G022082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G022082P03.a.lo = N3.frac (851357653761) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851357653761 : Int) * 549755813888 = (851357653761 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G022082P03AtanValue.lo = q11EdgeS000G022082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G022082P03.a.hi = N3.frac (425678826881) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425678826881 : Int) * 274877906944 = (425678826881 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G022082P03AtanValue.hi = q11EdgeS000G022082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G022082P03_exact : edge (q11EdgeS000G022082X - pinnedEdge 3) q11EdgeS000G022082Y = q11EdgeS000G022082P03 := by
  rw [q11EdgeS000G022082P03U_exact]
  exact q11EdgeS000G022082P03AtU_exact

end Li2Lean.P0.Q11Data
end
