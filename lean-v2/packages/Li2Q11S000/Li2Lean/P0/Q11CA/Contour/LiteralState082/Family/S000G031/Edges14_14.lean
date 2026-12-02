/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G031.Coordinates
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
def q11EdgeS000G031082E0U : Rat := ((12031561459299896169049 : Rat) / 5002919711718401005000)
def q11EdgeS000G031082E0LogArgument : Rat := ((144835027450022980611155831877192266385564401 : Rat) / 25029205641900528618149519113985010025000000)
def q11EdgeS000G031082E0AtanArgument : Rat := ((12031561459299896169049 : Rat) / 276688093550000000000)
theorem q11EdgeS000G031082E0U_exact : q11EdgeS000G031082X = q11EdgeS000G031082E0U := by
  have hBridge1 : q11EdgeS000G031082X = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082E0U = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031561459299896169049 : Int) * 5002919711718401005000 = (12031561459299896169049 : Int) * 5002919711718401005000 := rfl
  have hBridge6 : q11EdgeS000G031082X = q11EdgeS000G031082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G031082E0LogArgument_exact : q11EdgeS000G031082E0U ^ 2 + q11EdgeS000G031082Y ^ 2 = q11EdgeS000G031082E0LogArgument := by
  have hBridge1 : q11EdgeS000G031082E0U = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hInt2 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12031561459299896169049 : Int) * (12031561459299896169049 : Int) * (25029205641900528618149519113985010025000000 : Int) = (144758471148910647059553331877192266385564401 : Int) * 5002919711718401005000 * 5002919711718401005000 := rfl
  have hBridge6 : (q11EdgeS000G031082E0U * q11EdgeS000G031082E0U) = N3.frac (144758471148910647059553331877192266385564401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0U ^ 2) = (q11EdgeS000G031082E0U * q11EdgeS000G031082E0U) := pow_two q11EdgeS000G031082E0U
  have hBridge8 : (q11EdgeS000G031082E0U ^ 2) = N3.frac (144758471148910647059553331877192266385564401) (25029205641900528618149519113985010025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt10 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55337618710000000 : Int) * (55337618710000000 : Int) * (1001168225676021144725980764559400401 : Int) = (3062252044493342064100000000000000 : Int) * 1000583942343680201 * 1000583942343680201 := rfl
  have hBridge14 : (q11EdgeS000G031082Y * q11EdgeS000G031082Y) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G031082Y ^ 2) = (q11EdgeS000G031082Y * q11EdgeS000G031082Y) := pow_two q11EdgeS000G031082Y
  have hBridge16 : (q11EdgeS000G031082Y ^ 2) = N3.frac (3062252044493342064100000000000000) (1001168225676021144725980764559400401) := hBridge15.trans hBridge14
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1001168225676021144725980764559400401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144758471148910647059553331877192266385564401 : Int) * 1001168225676021144725980764559400401 + (3062252044493342064100000000000000 : Int) * 25029205641900528618149519113985010025000000) * (25029205641900528618149519113985010025000000 : Int) = (144835027450022980611155831877192266385564401 : Int) * 25029205641900528618149519113985010025000000 * 1001168225676021144725980764559400401 := rfl
  have hBridge21 : ((q11EdgeS000G031082E0U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = N3.frac (144835027450022980611155831877192266385564401) (25029205641900528618149519113985010025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G031082E0LogArgument = N3.frac (144835027450022980611155831877192266385564401) (25029205641900528618149519113985010025000000) := rfl
  have hInt23 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144835027450022980611155831877192266385564401 : Int) * 25029205641900528618149519113985010025000000 = (144835027450022980611155831877192266385564401 : Int) * 25029205641900528618149519113985010025000000 := rfl
  have hBridge26 : ((q11EdgeS000G031082E0U ^ 2) + (q11EdgeS000G031082Y ^ 2)) = q11EdgeS000G031082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G031082E0AtanArgument_exact : q11EdgeS000G031082E0U / q11EdgeS000G031082Y = q11EdgeS000G031082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G031082E0U = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge2 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
  have hInt3 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55337618710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12031561459299896169049 : Int) * 1000583942343680201 * (276688093550000000000 : Int) = (12031561459299896169049 : Int) * 5002919711718401005000 * (55337618710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G031082E0U / q11EdgeS000G031082Y) = N3.frac (12031561459299896169049) (276688093550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G031082E0AtanArgument = N3.frac (12031561459299896169049) (276688093550000000000) := rfl
  have hInt10 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12031561459299896169049 : Int) * 276688093550000000000 = (12031561459299896169049 : Int) * 276688093550000000000 := rfl
  have hBridge13 : (q11EdgeS000G031082E0U / q11EdgeS000G031082Y) = q11EdgeS000G031082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G031082E0LogK : Int := 3
def q11EdgeS000G031082E0LogDown : Rat := ((795309882527 : Rat) / 1099511627776)
def q11EdgeS000G031082E0LogUp : Rat := ((24853433829 : Rat) / 34359738368)
def q11EdgeS000G031082E0LogY : Rat := ((-304201745249 : Rat) / 1894821510303)
theorem q11EdgeS000G031082E0LogK_exact : logRed q11EdgeS000G031082E0LogArgument = q11EdgeS000G031082E0LogK := by
  have hBridge1 : q11EdgeS000G031082E0LogArgument = N3.frac (144835027450022980611155831877192266385564401) (25029205641900528618149519113985010025000000) := rfl
  have hInt2 : (25029205641900528618149519113985010025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9855813593499670648365935687874795497204399 : Int) * 144835027450022980611155831877192266385564401 + (57032054983285653323444622625735572542645411 : Int) * 25029205641900528618149519113985010025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G031082E0LogArgument.num = (144835027450022980611155831877192266385564401 : Int) ∧ q11EdgeS000G031082E0LogArgument.den = (25029205641900528618149519113985010025000000 : Nat) := N3.canonical hInt2 (-9855813593499670648365935687874795497204399) (57032054983285653323444622625735572542645411) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 144835027450022980611155831877192266385564401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (144835027450022980611155831877192266385564401 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 144835027450022980611155831877192266385564401 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25029205641900528618149519113985010025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25029205641900528618149519113985010025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25029205641900528618149519113985010025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100116822567602114472598076455940040100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144835027450022980611155831877192266385564401 : Int) * 1 * (100116822567602114472598076455940040100000000 : Int) = (144835027450022980611155831877192266385564401 : Int) * 25029205641900528618149519113985010025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G031082E0LogArgument / pow2z (2 : Int)) = N3.frac (144835027450022980611155831877192266385564401) (100116822567602114472598076455940040100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100116822567602114472598076455940040100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100116822567602114472598076455940040099999999 rfl
  have hInt41 : (4 : Int) * 100116822567602114472598076455940040100000000 < (144835027450022980611155831877192266385564401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34037792079660483943075189807816638756693202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G031082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G031082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G031082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 144835027450022980611155831877192266385564401 : Int) - (Nat.log2 25029205641900528618149519113985010025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G031082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G031082E0LogDown_exact : rdn (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK) = q11EdgeS000G031082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogArgument = N3.frac (144835027450022980611155831877192266385564401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200233645135204228945196152911880080200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144835027450022980611155831877192266385564401 : Int) * 1 * (200233645135204228945196152911880080200000000 : Int) = (144835027450022980611155831877192266385564401 : Int) * 25029205641900528618149519113985010025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK) = N3.frac (144835027450022980611155831877192266385564401) (200233645135204228945196152911880080200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200233645135204228945196152911880080200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795309882527 : Int) * 200233645135204228945196152911880080200000000 ≤ (144835027450022980611155831877192266385564401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124129545821670518767382975537183906588402176 rfl
  have hInt18 : (144835027450022980611155831877192266385564401 : Int) * 1099511627776 < ((795309882527 : Int)+1) * 200233645135204228945196152911880080200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76104099313533710177813177374696173611597823 rfl
  have hBridge19 : (rdn (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK)) = N3.frac (795309882527) 1099511627776 := root129_rdn_cert (795309882527 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082E0LogDown = N3.frac (795309882527) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795309882527 : Int) * 1099511627776 = (795309882527 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK)) = q11EdgeS000G031082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082E0LogUp_exact : rup (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK) = q11EdgeS000G031082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogArgument = N3.frac (144835027450022980611155831877192266385564401) (25029205641900528618149519113985010025000000) := rfl
  have hInt10 : (25029205641900528618149519113985010025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200233645135204228945196152911880080200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144835027450022980611155831877192266385564401 : Int) * 1 * (200233645135204228945196152911880080200000000 : Int) = (144835027450022980611155831877192266385564401 : Int) * 25029205641900528618149519113985010025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK) = N3.frac (144835027450022980611155831877192266385564401) (200233645135204228945196152911880080200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200233645135204228945196152911880080200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795309882528 : Int)-1) * 200233645135204228945196152911880080200000000 < (144835027450022980611155831877192266385564401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124129545821670518767382975537183906588402175 rfl
  have hInt18 : (144835027450022980611155831877192266385564401 : Int) * 1099511627776 ≤ (795309882528 : Int) * 200233645135204228945196152911880080200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76104099313533710177813177374696173611597824 rfl
  have hBridge19 : (rup (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK)) = N3.frac (795309882528) 1099511627776 := root129_rup_cert (795309882528 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G031082E0LogUp = N3.frac (24853433829) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795309882528 : Int) * 34359738368 = (24853433829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G031082E0LogArgument / pow2z q11EdgeS000G031082E0LogK)) = q11EdgeS000G031082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G031082E0LogY_exact : logCoordinate q11EdgeS000G031082E0LogDown = q11EdgeS000G031082E0LogY := by
  have hBridge1 : q11EdgeS000G031082E0LogDown = N3.frac (795309882527) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((795309882527 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-304201745249 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G031082E0LogDown - (1 : Rat)) = N3.frac (-304201745249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((795309882527 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1894821510303 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G031082E0LogDown + (1 : Rat)) = N3.frac (1894821510303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-304201745249 : Int) * 1099511627776 * (1894821510303 : Int) = (-304201745249 : Int) * 1099511627776 * (1894821510303 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G031082E0LogDown - (1 : Rat)) / (q11EdgeS000G031082E0LogDown + (1 : Rat))) = N3.frac (-304201745249) (1894821510303) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G031082E0LogDown = ((q11EdgeS000G031082E0LogDown - (1 : Rat)) / (q11EdgeS000G031082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G031082E0LogDown = N3.frac (-304201745249) (1894821510303) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt23 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-304201745249 : Int) * 1894821510303 = (-304201745249 : Int) * 1894821510303 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G031082E0LogDown = q11EdgeS000G031082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G031082E0LogH0 : Rat := ((231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668 : Rat) / 229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865)
def q11EdgeS000G031082E0LogH1 : Rat := ((21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803 : Rat) / 63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985)
def q11EdgeS000G031082E0LogH2 : Rat := ((3630646633231292525593303037284363421539901283443803898234160941255234419808 : Rat) / 17818476436782392059255035850745791111549810522243969031828251329422926729665)
def q11EdgeS000G031082E0LogH3 : Rat := ((144699124935732114704830449208055221790047216014775 : Rat) / 992576411973535878604880839790785155351178449881037)
def q11EdgeS000G031082E0LogH4 : Rat := ((4480742492365466525924212 : Rat) / 39493834114976361286669899)
def q11EdgeS000G031082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082E0LogP1 : Rat := ((92538701812537494072001 : Rat) / 3590348555906941935151809)
def q11EdgeS000G031082E0LogP2 : Rat := ((8563411333149730090653525294209060216172144001 : Rat) / 12890602752903063358504945971308898121443875972481)
def q11EdgeS000G031082E0LogP3 : Rat := ((792446967856447046434944465830871235914736373089441404804284034216001 : Rat) / 46281756978655563790272820391547509380648858499334984498255198258241368129)
def q11EdgeS000G031082E0LogP4 : Rat := ((73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001 : Rat) / 166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361)
def q11EdgeS000G031082E0LogP5 : Rat := ((6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001 : Rat) / 596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049)
def q11EdgeS000G031082E0LogP6 : Rat := ((627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001 : Rat) / 2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641)
theorem q11EdgeS000G031082E0LogH6_exact : hsum (q11EdgeS000G031082E0LogY ^ 2) 6 0 = q11EdgeS000G031082E0LogH6 := by
  have hBridge1 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt2 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge6 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge8 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G031082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G031082E0LogH5_exact : hsum (q11EdgeS000G031082E0LogY ^ 2) 5 1 = q11EdgeS000G031082E0LogH5 := by
  have hBridge1 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt2 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge6 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge8 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92538701812537494072001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3590348555906941935151809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH6)) = q11EdgeS000G031082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 5 0 q11EdgeS000G031082E0LogH6 q11EdgeS000G031082E0LogH5 q11EdgeS000G031082E0LogH6_exact hBridge32
theorem q11EdgeS000G031082E0LogH4_exact : hsum (q11EdgeS000G031082E0LogY ^ 2) 4 2 = q11EdgeS000G031082E0LogH4 := by
  have hBridge1 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt2 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge6 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge8 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogH4 = N3.frac (4480742492365466525924212) (39493834114976361286669899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39493834114976361286669899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92538701812537494072001 : Int) * (1 : Int) * (39493834114976361286669899 : Int) = (92538701812537494072001 : Int) * 3590348555906941935151809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH5) = N3.frac (92538701812537494072001) (39493834114976361286669899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39493834114976361286669899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39493834114976361286669899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39493834114976361286669899 + (92538701812537494072001 : Int) * 9) * (39493834114976361286669899 : Int) = (4480742492365466525924212 : Int) * 9 * 39493834114976361286669899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH5)) = N3.frac (4480742492365466525924212) (39493834114976361286669899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39493834114976361286669899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39493834114976361286669899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4480742492365466525924212 : Int) * 39493834114976361286669899 = (4480742492365466525924212 : Int) * 39493834114976361286669899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH5)) = q11EdgeS000G031082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 4 1 q11EdgeS000G031082E0LogH5 q11EdgeS000G031082E0LogH4 q11EdgeS000G031082E0LogH5_exact hBridge32
theorem q11EdgeS000G031082E0LogH3_exact : hsum (q11EdgeS000G031082E0LogY ^ 2) 3 3 = q11EdgeS000G031082E0LogH3 := by
  have hBridge1 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt2 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge6 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge8 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogH3 = N3.frac (144699124935732114704830449208055221790047216014775) (992576411973535878604880839790785155351178449881037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E0LogH4 = N3.frac (4480742492365466525924212) (39493834114976361286669899) := rfl
  have hInt19 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39493834114976361286669899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141796630281933696943554405684397879335882635697291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92538701812537494072001 : Int) * (4480742492365466525924212 : Int) * (141796630281933696943554405684397879335882635697291 : Int) = (414642093399773965896577646236763207737797188212 : Int) * 3590348555906941935151809 * 39493834114976361286669899 := rfl
  have hBridge23 : ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH4) = N3.frac (414642093399773965896577646236763207737797188212) (141796630281933696943554405684397879335882635697291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141796630281933696943554405684397879335882635697291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (992576411973535878604880839790785155351178449881037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141796630281933696943554405684397879335882635697291 + (414642093399773965896577646236763207737797188212 : Int) * 7) * (992576411973535878604880839790785155351178449881037 : Int) = (144699124935732114704830449208055221790047216014775 : Int) * 7 * 141796630281933696943554405684397879335882635697291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH4)) = N3.frac (144699124935732114704830449208055221790047216014775) (992576411973535878604880839790785155351178449881037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (992576411973535878604880839790785155351178449881037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (992576411973535878604880839790785155351178449881037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144699124935732114704830449208055221790047216014775 : Int) * 992576411973535878604880839790785155351178449881037 = (144699124935732114704830449208055221790047216014775 : Int) * 992576411973535878604880839790785155351178449881037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH4)) = q11EdgeS000G031082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 3 2 q11EdgeS000G031082E0LogH4 q11EdgeS000G031082E0LogH3 q11EdgeS000G031082E0LogH4_exact hBridge32
theorem q11EdgeS000G031082E0LogH2_exact : hsum (q11EdgeS000G031082E0LogY ^ 2) 2 4 = q11EdgeS000G031082E0LogH2 := by
  have hBridge1 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt2 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge6 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge8 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogH2 = N3.frac (3630646633231292525593303037284363421539901283443803898234160941255234419808) (17818476436782392059255035850745791111549810522243969031828251329422926729665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E0LogH3 = N3.frac (144699124935732114704830449208055221790047216014775) (992576411973535878604880839790785155351178449881037) := rfl
  have hInt19 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (992576411973535878604880839790785155351178449881037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3563695287356478411851007170149158222309962104448793806365650265884585345933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92538701812537494072001 : Int) * (144699124935732114704830449208055221790047216014775 : Int) * (3563695287356478411851007170149158222309962104448793806365650265884585345933 : Int) = (13390269174962822748459173427041039845987835799002018373702135074129814775 : Int) * 3590348555906941935151809 * 992576411973535878604880839790785155351178449881037 := rfl
  have hBridge23 : ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH3) = N3.frac (13390269174962822748459173427041039845987835799002018373702135074129814775) (3563695287356478411851007170149158222309962104448793806365650265884585345933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3563695287356478411851007170149158222309962104448793806365650265884585345933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17818476436782392059255035850745791111549810522243969031828251329422926729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3563695287356478411851007170149158222309962104448793806365650265884585345933 + (13390269174962822748459173427041039845987835799002018373702135074129814775 : Int) * 5) * (17818476436782392059255035850745791111549810522243969031828251329422926729665 : Int) = (3630646633231292525593303037284363421539901283443803898234160941255234419808 : Int) * 5 * 3563695287356478411851007170149158222309962104448793806365650265884585345933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH3)) = N3.frac (3630646633231292525593303037284363421539901283443803898234160941255234419808) (17818476436782392059255035850745791111549810522243969031828251329422926729665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17818476436782392059255035850745791111549810522243969031828251329422926729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17818476436782392059255035850745791111549810522243969031828251329422926729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3630646633231292525593303037284363421539901283443803898234160941255234419808 : Int) * 17818476436782392059255035850745791111549810522243969031828251329422926729665 = (3630646633231292525593303037284363421539901283443803898234160941255234419808 : Int) * 17818476436782392059255035850745791111549810522243969031828251329422926729665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH3)) = q11EdgeS000G031082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 2 3 q11EdgeS000G031082E0LogH3 q11EdgeS000G031082E0LogH2 q11EdgeS000G031082E0LogH3_exact hBridge32
theorem q11EdgeS000G031082E0LogH1_exact : hsum (q11EdgeS000G031082E0LogY ^ 2) 1 5 = q11EdgeS000G031082E0LogH1 := by
  have hBridge1 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt2 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge6 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge8 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogH1 = N3.frac (21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803) (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E0LogH2 = N3.frac (3630646633231292525593303037284363421539901283443803898234160941255234419808) (17818476436782392059255035850745791111549810522243969031828251329422926729665) := rfl
  have hInt19 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17818476436782392059255035850745791111549810522243969031828251329422926729665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92538701812537494072001 : Int) * (3630646633231292525593303037284363421539901283443803898234160941255234419808 : Int) * (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) = (335975326179283760096115256735449164874086516348930879812431988936550183536488201192654414612595808 : Int) * 3590348555906941935151809 * 17818476436782392059255035850745791111549810522243969031828251329422926729665 := rfl
  have hBridge23 : ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH2) = N3.frac (335975326179283760096115256735449164874086516348930879812431988936550183536488201192654414612595808) (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 + (335975326179283760096115256735449164874086516348930879812431988936550183536488201192654414612595808 : Int) * 3) * (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) = (21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803 : Int) * 3 * 63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH2)) = N3.frac (21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803) (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803 : Int) * 63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 = (21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803 : Int) * 63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH2)) = q11EdgeS000G031082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 1 4 q11EdgeS000G031082E0LogH2 q11EdgeS000G031082E0LogH1 q11EdgeS000G031082E0LogH2_exact hBridge32
theorem q11EdgeS000G031082E0LogH0_exact : hsum (q11EdgeS000G031082E0LogY ^ 2) 0 6 = q11EdgeS000G031082E0LogH0 := by
  have hBridge1 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt2 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge6 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge8 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G031082E0LogH0 = N3.frac (231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668) (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G031082E0LogH1 = N3.frac (21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803) (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985) := rfl
  have hInt19 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (92538701812537494072001 : Int) * (21660822373933794986903490343648529771133390763129958672369059378985936687153013198428975109838833803 : Int) * (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) = (2004464382675799979343258581081210582113924684199601732172456831829667983605057130986810363637926275521415302055615554649803 : Int) * 3590348555906941935151809 * 63974541143263533680422125260739241818777912740343083377669882170148159510849574991708962085678713985 := rfl
  have hBridge23 : ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH1) = N3.frac (2004464382675799979343258581081210582113924684199601732172456831829667983605057130986810363637926275521415302055615554649803) (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 + (2004464382675799979343258581081210582113924684199601732172456831829667983605057130986810363637926275521415302055615554649803 : Int) * 1) * (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) = (231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668 : Int) * 1 * 229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH1)) = N3.frac (231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668) (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668 : Int) * 229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 = (231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668 : Int) * 229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G031082E0LogY ^ 2) * q11EdgeS000G031082E0LogH1)) = q11EdgeS000G031082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 0 5 q11EdgeS000G031082E0LogH1 q11EdgeS000G031082E0LogH0 q11EdgeS000G031082E0LogH1_exact hBridge32
theorem q11EdgeS000G031082E0LogP0_exact : (q11EdgeS000G031082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G031082E0LogP0 := by
  have hBridge1 : q11EdgeS000G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G031082E0LogP1_exact : (q11EdgeS000G031082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G031082E0LogP1 := by
  have hBridge1 : q11EdgeS000G031082E0LogP1 = N3.frac (92538701812537494072001) (3590348555906941935151809) := rfl
  have hBridge2 : q11EdgeS000G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt4 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge8 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge10 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (92538701812537494072001 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1 * 3590348555906941935151809 := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogP0 * (q11EdgeS000G031082E0LogY ^ 2)) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92538701812537494072001 : Int) * 3590348555906941935151809 = (92538701812537494072001 : Int) * 3590348555906941935151809 := rfl
  have hBridge19 : (q11EdgeS000G031082E0LogP0 * (q11EdgeS000G031082E0LogY ^ 2)) = q11EdgeS000G031082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 0 q11EdgeS000G031082E0LogP0 q11EdgeS000G031082E0LogP1 q11EdgeS000G031082E0LogP0_exact hBridge19
theorem q11EdgeS000G031082E0LogP2_exact : (q11EdgeS000G031082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G031082E0LogP2 := by
  have hBridge1 : q11EdgeS000G031082E0LogP2 = N3.frac (8563411333149730090653525294209060216172144001) (12890602752903063358504945971308898121443875972481) := rfl
  have hBridge2 : q11EdgeS000G031082E0LogP1 = N3.frac (92538701812537494072001) (3590348555906941935151809) := rfl
  have hBridge3 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt4 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge8 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge10 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge9.trans hBridge8
  have hInt11 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12890602752903063358504945971308898121443875972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92538701812537494072001 : Int) * (92538701812537494072001 : Int) * (12890602752903063358504945971308898121443875972481 : Int) = (8563411333149730090653525294209060216172144001 : Int) * 3590348555906941935151809 * 3590348555906941935151809 := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogP1 * (q11EdgeS000G031082E0LogY ^ 2)) = N3.frac (8563411333149730090653525294209060216172144001) (12890602752903063358504945971308898121443875972481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12890602752903063358504945971308898121443875972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12890602752903063358504945971308898121443875972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8563411333149730090653525294209060216172144001 : Int) * 12890602752903063358504945971308898121443875972481 = (8563411333149730090653525294209060216172144001 : Int) * 12890602752903063358504945971308898121443875972481 := rfl
  have hBridge19 : (q11EdgeS000G031082E0LogP1 * (q11EdgeS000G031082E0LogY ^ 2)) = q11EdgeS000G031082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 1 q11EdgeS000G031082E0LogP1 q11EdgeS000G031082E0LogP2 q11EdgeS000G031082E0LogP1_exact hBridge19
theorem q11EdgeS000G031082E0LogP3_exact : (q11EdgeS000G031082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G031082E0LogP3 := by
  have hBridge1 : q11EdgeS000G031082E0LogP3 = N3.frac (792446967856447046434944465830871235914736373089441404804284034216001) (46281756978655563790272820391547509380648858499334984498255198258241368129) := rfl
  have hBridge2 : q11EdgeS000G031082E0LogP2 = N3.frac (8563411333149730090653525294209060216172144001) (12890602752903063358504945971308898121443875972481) := rfl
  have hBridge3 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt4 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge8 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge10 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge9.trans hBridge8
  have hInt11 : (12890602752903063358504945971308898121443875972481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46281756978655563790272820391547509380648858499334984498255198258241368129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8563411333149730090653525294209060216172144001 : Int) * (92538701812537494072001 : Int) * (46281756978655563790272820391547509380648858499334984498255198258241368129 : Int) = (792446967856447046434944465830871235914736373089441404804284034216001 : Int) * 12890602752903063358504945971308898121443875972481 * 3590348555906941935151809 := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogP2 * (q11EdgeS000G031082E0LogY ^ 2)) = N3.frac (792446967856447046434944465830871235914736373089441404804284034216001) (46281756978655563790272820391547509380648858499334984498255198258241368129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46281756978655563790272820391547509380648858499334984498255198258241368129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46281756978655563790272820391547509380648858499334984498255198258241368129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (792446967856447046434944465830871235914736373089441404804284034216001 : Int) * 46281756978655563790272820391547509380648858499334984498255198258241368129 = (792446967856447046434944465830871235914736373089441404804284034216001 : Int) * 46281756978655563790272820391547509380648858499334984498255198258241368129 := rfl
  have hBridge19 : (q11EdgeS000G031082E0LogP2 * (q11EdgeS000G031082E0LogY ^ 2)) = q11EdgeS000G031082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 2 q11EdgeS000G031082E0LogP2 q11EdgeS000G031082E0LogP3 q11EdgeS000G031082E0LogP2_exact hBridge19
theorem q11EdgeS000G031082E0LogP4_exact : (q11EdgeS000G031082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G031082E0LogP4 := by
  have hBridge1 : q11EdgeS000G031082E0LogP4 = N3.frac (73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001) (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361) := rfl
  have hBridge2 : q11EdgeS000G031082E0LogP3 = N3.frac (792446967856447046434944465830871235914736373089441404804284034216001) (46281756978655563790272820391547509380648858499334984498255198258241368129) := rfl
  have hBridge3 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt4 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge8 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge10 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge9.trans hBridge8
  have hInt11 : (46281756978655563790272820391547509380648858499334984498255198258241368129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (792446967856447046434944465830871235914736373089441404804284034216001 : Int) * (92538701812537494072001 : Int) * (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 : Int) = (73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001 : Int) * 46281756978655563790272820391547509380648858499334984498255198258241368129 * 3590348555906941935151809 := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogP3 * (q11EdgeS000G031082E0LogY ^ 2)) = N3.frac (73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001) (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001 : Int) * 166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 = (73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001 : Int) * 166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 := rfl
  have hBridge19 : (q11EdgeS000G031082E0LogP3 * (q11EdgeS000G031082E0LogY ^ 2)) = q11EdgeS000G031082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 3 q11EdgeS000G031082E0LogP3 q11EdgeS000G031082E0LogP4 q11EdgeS000G031082E0LogP3_exact hBridge19
theorem q11EdgeS000G031082E0LogP5_exact : (q11EdgeS000G031082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G031082E0LogP5 := by
  have hBridge1 : q11EdgeS000G031082E0LogP5 = N3.frac (6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001) (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049) := rfl
  have hBridge2 : q11EdgeS000G031082E0LogP4 = N3.frac (73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001) (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361) := rfl
  have hBridge3 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt4 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge8 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge10 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge9.trans hBridge8
  have hInt11 : (166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73332013660717237599409450861711163955561429074279514534044294279713666168093961989080288001 : Int) * (92538701812537494072001 : Int) * (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 : Int) = (6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001 : Int) * 166167639333152035533563961716205822905916656468423593188752940701683531197011883095347953469295361 * 3590348555906941935151809 := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogP4 * (q11EdgeS000G031082E0LogY ^ 2)) = N3.frac (6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001) (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001 : Int) * 596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 = (6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001 : Int) * 596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 := rfl
  have hBridge19 : (q11EdgeS000G031082E0LogP4 * (q11EdgeS000G031082E0LogY ^ 2)) = q11EdgeS000G031082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 4 q11EdgeS000G031082E0LogP4 q11EdgeS000G031082E0LogP5 q11EdgeS000G031082E0LogP4_exact hBridge19
theorem q11EdgeS000G031082E0LogP6_exact : (q11EdgeS000G031082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G031082E0LogP6 := by
  have hBridge1 : q11EdgeS000G031082E0LogP6 = N3.frac (627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001) (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641) := rfl
  have hBridge2 : q11EdgeS000G031082E0LogP5 = N3.frac (6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001) (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049) := rfl
  have hBridge3 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hInt4 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge8 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge10 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge9.trans hBridge8
  have hInt11 : (596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6786049345462038510890637747078114657131685956006535244929274318912561204145863466622180345225912635306579310360001 : Int) * (92538701812537494072001 : Int) * (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 : Int) = (627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001 : Int) * 596599743918247974749656783863380630600320209850570916068873624608365481835805549505644150620667675613107730260083794458049 * 3590348555906941935151809 := rfl
  have hBridge15 : (q11EdgeS000G031082E0LogP5 * (q11EdgeS000G031082E0LogY ^ 2)) = N3.frac (627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001) (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001 : Int) * 2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 = (627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001 : Int) * 2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 := rfl
  have hBridge19 : (q11EdgeS000G031082E0LogP5 * (q11EdgeS000G031082E0LogY ^ 2)) = q11EdgeS000G031082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0LogY ^ 2) 5 q11EdgeS000G031082E0LogP5 q11EdgeS000G031082E0LogP6 q11EdgeS000G031082E0LogP5_exact hBridge19
def q11EdgeS000G031082E0LogPositive : QI := ⟨((1930249819779 : Rat) / 1099511627776), ((965124909997 : Rat) / 549755813888)⟩
theorem q11EdgeS000G031082E0LogPositive_exact : logPos q11EdgeS000G031082E0LogArgument q11EdgeS000G031082E0LogK = q11EdgeS000G031082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G031082E0LogArgument q11EdgeS000G031082E0LogK q11EdgeS000G031082E0LogDown q11EdgeS000G031082E0LogUp q11EdgeS000G031082E0LogY q11EdgeS000G031082E0LogH0 q11EdgeS000G031082E0LogP6 q11EdgeS000G031082E0LogPositive
    q11EdgeS000G031082E0LogDown_exact q11EdgeS000G031082E0LogUp_exact q11EdgeS000G031082E0LogY_exact q11EdgeS000G031082E0LogH0_exact q11EdgeS000G031082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E0LogDown = N3.frac (795309882527) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082E0LogUp = N3.frac (24853433829) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G031082E0LogY = N3.frac (-304201745249) (1894821510303) := rfl
  have hBridge7 : q11EdgeS000G031082E0LogH0 = N3.frac (231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668) (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865) := rfl
  have hBridge8 : q11EdgeS000G031082E0LogP6 = N3.frac (627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001) (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (795309882527 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 795309882526 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G031082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1894821510303 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1894821510302 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-304201745249 : Int) * 1 < (0 : Int) * 1894821510303 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 304201745248 rfl
  have hBridge16 : q11EdgeS000G031082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G031082E0LogY) = N3.frac (304201745249) (1894821510303) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-304201745249) (1894821510303))
  have hInt18 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-304201745249 : Int) * (231695365791201270257961120368482753363237205476669404418688802306050378490390193690659808352594981386567891452187876420998668 : Int) * (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 : Int) = (-70482134639788878140697489252479815547253582342372453775966525973714060968893706895693862131199260895832622505981541046706930677104328332 : Int) * 1894821510303 * 229690901408525470278617861787401542781123280792469802686516345474220710506785136559672997988957055111046476150132260866348865 := rfl
  have hBridge22 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0) = N3.frac (-70482134639788878140697489252479815547253582342372453775966525973714060968893706895693862131199260895832622505981541046706930677104328332) (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70482134639788878140697489252479815547253582342372453775966525973714060968893706895693862131199260895832622505981541046706930677104328332 : Int) * (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 : Int) = (-140964269279577756281394978504959631094507164684744907551933051947428121937787413791387724262398521791665245011963082093413861354208656664 : Int) * 1 * 435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) = N3.frac (-140964269279577756281394978504959631094507164684744907551933051947428121937787413791387724262398521791665245011963082093413861354208656664) (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4058709624899730507285479166925241013452382120560517637593607858420781919760508827983132643483537278744952349755437718735330359459503454963682141916912366984223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (304201745249 : Int) * (627972196864876818420461352869358013795320518486608587193154798400763452912575985898899057829982884796939109725745145105573467302724432001 : Int) * (4058709624899730507285479166925241013452382120560517637593607858420781919760508827983132643483537278744952349755437718735330359459503454963682141916912366984223 : Int) = (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249 : Int) * 1894821510303 * 2142001029031332980534396231243606135432550299433984627325193556801689607191337445290114633309515546322972203972698801024061956500173297137696960641 := rfl
  have hBridge32 : ((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) = N3.frac (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249) (4058709624899730507285479166925241013452382120560517637593607858420781919760508827983132643483537278744952349755437718735330359459503454963682141916912366984223) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1894821510303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-304201745249 : Int) * (-304201745249 : Int) * (3590348555906941935151809 : Int) = (92538701812537494072001 : Int) * 1894821510303 * 1894821510303 := rfl
  have hBridge37 : (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) = N3.frac (92538701812537494072001) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G031082E0LogY ^ 2) = (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogY) := pow_two q11EdgeS000G031082E0LogY
  have hBridge39 : (q11EdgeS000G031082E0LogY ^ 2) = N3.frac (92538701812537494072001) (3590348555906941935151809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3590348555906941935151809 - (92538701812537494072001 : Int) * 1) * (3590348555906941935151809 : Int) = (3497809854094404441079808 : Int) * 1 * 3590348555906941935151809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2)) = N3.frac (3497809854094404441079808) (3590348555906941935151809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4058709624899730507285479166925241013452382120560517637593607858420781919760508827983132643483537278744952349755437718735330359459503454963682141916912366984223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3590348555906941935151809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3954099246861546823060621269722722405805070561614363135687897360193721571077576613610471508206255720901863955501082868631064605438383944909391281731951317221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3497809854094404441079808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249 : Int) * 3590348555906941935151809 * (3954099246861546823060621269722722405805070561614363135687897360193721571077576613610471508206255720901863955501082868631064605438383944909391281731951317221376 : Int) = (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249 : Int) * 4058709624899730507285479166925241013452382120560517637593607858420781919760508827983132643483537278744952349755437718735330359459503454963682141916912366984223 * (3497809854094404441079808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))) = N3.frac (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249) (3954099246861546823060621269722722405805070561614363135687897360193721571077576613610471508206255720901863955501082868631064605438383944909391281731951317221376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3954099246861546823060621269722722405805070561614363135687897360193721571077576613610471508206255720901863955501082868631064605438383944909391281731951317221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249 : Int) * (1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 : Int) = (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249 : Int) * 1 * 3954099246861546823060621269722722405805070561614363135687897360193721571077576613610471508206255720901863955501082868631064605438383944909391281731951317221376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2)))) = N3.frac (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249) (1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G031082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G031082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G031082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G031082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((24853433829 : Int) * 1099511627776 - (795309882527 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G031082E0LogUp - q11EdgeS000G031082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795309882527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (795309882527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (795309882527 : Int) = (1 : Int) * 1099511627776 * (795309882527 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G031082E0LogUp - q11EdgeS000G031082E0LogDown) / q11EdgeS000G031082E0LogDown) = N3.frac (1) (795309882527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (761164105020847763439169594421624063117476083110764903619920241837291402432433498120015765329704226273608811433958452211479936546888909395057821733400628565114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-140964269279577756281394978504959631094507164684744907551933051947428121937787413791387724262398521791665245011963082093413861354208656664 : Int) * 1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 - (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249 : Int) * 435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095) * (761164105020847763439169594421624063117476083110764903619920241837291402432433498120015765329704226273608811433958452211479936546888909395057821733400628565114880 : Int) = (-246533105154208746694763411681874053155249154577669440398501450613936041122362422239222344840884693292450275495421402454518846260180825992508004264819588393121121 : Int) * 435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 * 1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) = N3.frac (-246533105154208746694763411681874053155249154577669440398501450613936041122362422239222344840884693292450275495421402454518846260180825992508004264819588393121121) (761164105020847763439169594421624063117476083110764903619920241837291402432433498120015765329704226273608811433958452211479936546888909395057821733400628565114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G031082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (761164105020847763439169594421624063117476083110764903619920241837291402432433498120015765329704226273608811433958452211479936546888909395057821733400628565114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (72590265752873207420269927446520239173648460684849253046028160270432605975383138477326942952127859713898545401950688573024743704499140681749136136379301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-246533105154208746694763411681874053155249154577669440398501450613936041122362422239222344840884693292450275495421402454518846260180825992508004264819588393121121 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 761164105020847763439169594421624063117476083110764903619920241837291402432433498120015765329704226273608811433958452211479936546888909395057821733400628565114880) * (72590265752873207420269927446520239173648460684849253046028160270432605975383138477326942952127859713898545401950688573024743704499140681749136136379301888000000000000000000000 : Int) = (127435985075158640816285758825988580109851509297680966405441327788579453632529034209415327803025991181357305022810379997916585695841098111779900708136794562400291641298467697263 : Int) * 761164105020847763439169594421624063117476083110764903619920241837291402432433498120015765329704226273608811433958452211479936546888909395057821733400628565114880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) + ((q11EdgeS000G031082E0LogK : Rat) * L2.lo)) = N3.frac (127435985075158640816285758825988580109851509297680966405441327788579453632529034209415327803025991181357305022810379997916585695841098111779900708136794562400291641298467697263) (72590265752873207420269927446520239173648460684849253046028160270432605975383138477326942952127859713898545401950688573024743704499140681749136136379301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-140964269279577756281394978504959631094507164684744907551933051947428121937787413791387724262398521791665245011963082093413861354208656664 : Int) * 1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 + (191030238254144134392906815034614341690740719992965900459307879939730996510021047130771907459562572275028586151755982888104199110477008827216425313249 : Int) * 435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095) * (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 : Int) = (-82177701669038487746357476066445268526198703825266362001305902420089657856256518308835379516730108182862364947883130372555579812113530892480235822620980300639797 : Int) * 435223260709759701593574035079396702390440281870021982235985308585159005434428352985111691533243488881320289317619679507979139608589856095 * 1977049623430773411530310634861361202902535280807181567843948680096860785538788306805235754103127860450931977750541434315532302719191972454695640865975658610688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) = N3.frac (-82177701669038487746357476066445268526198703825266362001305902420089657856256518308835379516730108182862364947883130372555579812113530892480235822620980300639797) (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795309882527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-82177701669038487746357476066445268526198703825266362001305902420089657856256518308835379516730108182862364947883130372555579812113530892480235822620980300639797 : Int) * 795309882527 + (1 : Int) * 253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960) * (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 : Int) = (-82177701668719465722471498523385962787204226496169455584892416999459530947719391745114717151114970273095108050765227820163825626717857842766040763829663604043317 : Int) * 253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 * 795309882527 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) + ((q11EdgeS000G031082E0LogUp - q11EdgeS000G031082E0LogDown) / q11EdgeS000G031082E0LogDown)) = N3.frac (-82177701668719465722471498523385962787204226496169455584892416999459530947719391745114717151114970273095108050765227820163825626717857842766040763829663604043317) (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G031082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (24196755250957735806756642482173413057882820228283084348676053423477535325127712825775647650709286571299515133983562857674914568166380227249712045459767296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-82177701668719465722471498523385962787204226496169455584892416999459530947719391745114717151114970273095108050765227820163825626717857842766040763829663604043317 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960) * (24196755250957735806756642482173413057882820228283084348676053423477535325127712825775647650709286571299515133983562857674914568166380227249712045459767296000000000000000000000 : Int) = (42478661696425940801474538386471326251240747642697560505189802968891926915228896251713718899367488233482175615790653287245496541352331821359683145914832409534798480538114628059 : Int) * 253721368340282587813056531473874687705825361036921634539973413945763800810811166040005255109901408757869603811319484070493312182296303131685940577800209521704960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) + ((q11EdgeS000G031082E0LogUp - q11EdgeS000G031082E0LogDown) / q11EdgeS000G031082E0LogDown)) + ((q11EdgeS000G031082E0LogK : Rat) * L2.hi)) = N3.frac (42478661696425940801474538386471326251240747642697560505189802968891926915228896251713718899367488233482175615790653287245496541352331821359683145914832409534798480538114628059) (24196755250957735806756642482173413057882820228283084348676053423477535325127712825775647650709286571299515133983562857674914568166380227249712045459767296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (72590265752873207420269927446520239173648460684849253046028160270432605975383138477326942952127859713898545401950688573024743704499140681749136136379301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930249819779 : Int) * 72590265752873207420269927446520239173648460684849253046028160270432605975383138477326942952127859713898545401950688573024743704499140681749136136379301888000000000000000000000 ≤ (127435985075158640816285758825988580109851509297680966405441327788579453632529034209415327803025991181357305022810379997916585695841098111779900708136794562400291641298467697263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32494490932355091950965123358892758712560306500942746722311859862092990839704226943922024932329907093215988572410410585312285915801406508058242485815825469204924072195509977088 rfl
  have hInt115 : (127435985075158640816285758825988580109851509297680966405441327788579453632529034209415327803025991181357305022810379997916585695841098111779900708136794562400291641298467697263 : Int) * 1099511627776 < ((1930249819779 : Int)+1) * 72590265752873207420269927446520239173648460684849253046028160270432605975383138477326942952127859713898545401950688573024743704499140681749136136379301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40095774820518115469304804087627480461088154183906506323716300408339615135678911533404918019797952620682556829540277987712457788697734173690893650563476418795075927804490022911 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) + ((q11EdgeS000G031082E0LogK : Rat) * L2.lo))) = N3.frac (1930249819779) 1099511627776 := root129_rdn_cert (1930249819779 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (24196755250957735806756642482173413057882820228283084348676053423477535325127712825775647650709286571299515133983562857674914568166380227249712045459767296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930249819994 : Int)-1) * 24196755250957735806756642482173413057882820228283084348676053423477535325127712825775647650709286571299515133983562857674914568166380227249712045459767296000000000000000000000 < (42478661696425940801474538386471326251240747642697560505189802968891926915228896251713718899367488233482175615790653287245496541352331821359683145914832409534798480538114628059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7460650218623977954997236862524944951026859246701389625916092181483669664334848209448381384172408539924882057936677792871695513316952134610251242178191324593871107227893366783 rfl
  have hInt119 : (42478661696425940801474538386471326251240747642697560505189802968891926915228896251713718899367488233482175615790653287245496541352331821359683145914832409534798480538114628059 : Int) * 1099511627776 ≤ (1930249819994 : Int) * 24196755250957735806756642482173413057882820228283084348676053423477535325127712825775647650709286571299515133983562857674914568166380227249712045459767296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16736105032333757851759405619648468106855960981581694722759961241993865660792864616327266266536878031374633076046885064803219054849428092639460803281575971406128892772106633216 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) + ((q11EdgeS000G031082E0LogUp - q11EdgeS000G031082E0LogDown) / q11EdgeS000G031082E0LogDown)) + ((q11EdgeS000G031082E0LogK : Rat) * L2.hi))) = N3.frac (1930249819994) 1099511627776 := root129_rup_cert (1930249819994 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G031082E0LogPositive.lo = N3.frac (1930249819779) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G031082E0LogPositive.hi = N3.frac (965124909997) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930249819779 : Int) * 1099511627776 = (1930249819779 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) + ((q11EdgeS000G031082E0LogK : Rat) * L2.lo))) = q11EdgeS000G031082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930249819994 : Int) * 549755813888 = (965124909997 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G031082E0LogY * q11EdgeS000G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G031082E0LogY) * q11EdgeS000G031082E0LogP6) / ((1 : Rat) - (q11EdgeS000G031082E0LogY ^ 2))))) + ((q11EdgeS000G031082E0LogUp - q11EdgeS000G031082E0LogDown) / q11EdgeS000G031082E0LogDown)) + ((q11EdgeS000G031082E0LogK : Rat) * L2.hi))) = q11EdgeS000G031082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G031082E0LogValue : QI := ⟨((1930249819779 : Rat) / 1099511627776), ((965124909997 : Rat) / 549755813888)⟩
theorem q11EdgeS000G031082E0LogValue_exact : logI q11EdgeS000G031082E0LogArgument = q11EdgeS000G031082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G031082E0LogArgument q11EdgeS000G031082E0LogK q11EdgeS000G031082E0LogPositive q11EdgeS000G031082E0LogValue q11EdgeS000G031082E0LogK_exact q11EdgeS000G031082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E0LogArgument = N3.frac (144835027450022980611155831877192266385564401) (25029205641900528618149519113985010025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25029205641900528618149519113985010025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25029205641900528618149519113985010024999999 rfl
  have hInt7 : (0 : Int) * 25029205641900528618149519113985010025000000 < (144835027450022980611155831877192266385564401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144835027450022980611155831877192266385564400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G031082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082E0LogPositive.lo = N3.frac (1930249819779) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G031082E0LogPositive.hi = N3.frac (965124909997) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G031082E0LogValue.lo = N3.frac (1930249819779) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G031082E0LogValue.hi = N3.frac (965124909997) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930249819779 : Int) * 1099511627776 = (1930249819779 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G031082E0LogPositive.lo = q11EdgeS000G031082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965124909997 : Int) * 549755813888 = (965124909997 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G031082E0LogPositive.hi = q11EdgeS000G031082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G031082E0AtanMagnitude : Rat := ((12031561459299896169049 : Rat) / 276688093550000000000)
def q11EdgeS000G031082E0AtanReduced : Rat := ((276688093550000000000 : Rat) / 12031561459299896169049)
def q11EdgeS000G031082E0AtanRatio : Rat := ((276688093550000000000 : Rat) / 12031561459299896169049)
def q11EdgeS000G031082E0AtanDown : Rat := ((25285311233 : Rat) / 1099511627776)
def q11EdgeS000G031082E0AtanUp : Rat := ((12642655617 : Rat) / 549755813888)
def q11EdgeS000G031082E0AtanIndex : Nat := 0
theorem q11EdgeS000G031082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G031082E0AtanArgument = q11EdgeS000G031082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G031082E0AtanArgument = N3.frac (12031561459299896169049) (276688093550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (0 : Int) * 276688093550000000000 ≤ (12031561459299896169049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031561459299896169049 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G031082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G031082E0AtanMagnitude = N3.frac (12031561459299896169049) (276688093550000000000) := rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031561459299896169049 : Int) * 276688093550000000000 = (12031561459299896169049 : Int) * 276688093550000000000 := rfl
  have hBridge11 : q11EdgeS000G031082E0AtanArgument = q11EdgeS000G031082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G031082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G031082E0AtanMagnitude = q11EdgeS000G031082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G031082E0AtanMagnitude = N3.frac (12031561459299896169049) (276688093550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt5 : (1 : Int) * 276688093550000000000 < (12031561459299896169049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11754873365749896169048 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (276688093550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 276688093550000000000 * (12031561459299896169049 : Int) = (276688093550000000000 : Int) * 1 * (12031561459299896169049 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G031082E0AtanMagnitude) = N3.frac (276688093550000000000) (12031561459299896169049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G031082E0AtanReduced = N3.frac (276688093550000000000) (12031561459299896169049) := rfl
  have hInt14 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (276688093550000000000 : Int) * 12031561459299896169049 = (276688093550000000000 : Int) * 12031561459299896169049 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G031082E0AtanMagnitude) = q11EdgeS000G031082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G031082E0AtanIndex_exact : atIdx q11EdgeS000G031082E0AtanReduced = q11EdgeS000G031082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G031082E0AtanReduced = N3.frac (276688093550000000000) (12031561459299896169049) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12031561459299896169049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12031561459299896169048 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (276688093550000000000 : Int) * 8 < (1 : Int) * 12031561459299896169049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9818056710899896169048 rfl
  have hBridge13 : q11EdgeS000G031082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G031082E0AtanIndex]
theorem q11EdgeS000G031082E0AtanRatio_exact : (q11EdgeS000G031082E0AtanReduced - (q11EdgeS000G031082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G031082E0AtanReduced * ((q11EdgeS000G031082E0AtanIndex : Rat) / 4)) = q11EdgeS000G031082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G031082E0AtanReduced = N3.frac (276688093550000000000) (12031561459299896169049) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G031082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G031082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G031082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((276688093550000000000 : Int) * 1 - (0 : Int) * 12031561459299896169049) * (12031561459299896169049 : Int) = (276688093550000000000 : Int) * 12031561459299896169049 * 1 := rfl
  have hBridge16 : (q11EdgeS000G031082E0AtanReduced - ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (276688093550000000000) (12031561459299896169049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (276688093550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12031561459299896169049 * 1 := rfl
  have hBridge22 : (q11EdgeS000G031082E0AtanReduced * ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G031082E0AtanReduced * ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (276688093550000000000 : Int) * 1 * (12031561459299896169049 : Int) = (276688093550000000000 : Int) * 12031561459299896169049 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082E0AtanReduced - ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082E0AtanReduced * ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (276688093550000000000) (12031561459299896169049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G031082E0AtanRatio = N3.frac (276688093550000000000) (12031561459299896169049) := rfl
  have hInt35 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12031561459299896169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (276688093550000000000 : Int) * 12031561459299896169049 = (276688093550000000000 : Int) * 12031561459299896169049 := rfl
  have hBridge38 : ((q11EdgeS000G031082E0AtanReduced - ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G031082E0AtanReduced * ((q11EdgeS000G031082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G031082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G031082E0AtanDown_exact : rdn q11EdgeS000G031082E0AtanRatio = q11EdgeS000G031082E0AtanDown := by
  have hBridge1 : q11EdgeS000G031082E0AtanRatio = N3.frac (276688093550000000000) (12031561459299896169049) := rfl
  have hInt2 : 0 < (12031561459299896169049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25285311233 : Int) * 12031561459299896169049 ≤ (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8033129525811653372583 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 < ((25285311233 : Int)+1) * 12031561459299896169049 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3998431933488242796465 rfl
  have hBridge5 : (rdn q11EdgeS000G031082E0AtanRatio) = N3.frac (25285311233) 1099511627776 := root129_rdn_cert (25285311233 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25285311233 : Int) * 1099511627776 = (25285311233 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G031082E0AtanRatio) = q11EdgeS000G031082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G031082E0AtanUp_exact : rup q11EdgeS000G031082E0AtanRatio = q11EdgeS000G031082E0AtanUp := by
  have hBridge1 : q11EdgeS000G031082E0AtanRatio = N3.frac (276688093550000000000) (12031561459299896169049) := rfl
  have hInt2 : 0 < (12031561459299896169049 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25285311234 : Int)-1) * 12031561459299896169049 < (276688093550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8033129525811653372582 rfl
  have hInt4 : (276688093550000000000 : Int) * 1099511627776 ≤ (25285311234 : Int) * 12031561459299896169049 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3998431933488242796466 rfl
  have hBridge5 : (rup q11EdgeS000G031082E0AtanRatio) = N3.frac (25285311234) 1099511627776 := root129_rup_cert (25285311234 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G031082E0AtanUp = N3.frac (12642655617) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25285311234 : Int) * 549755813888 = (12642655617 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G031082E0AtanRatio) = q11EdgeS000G031082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G031082E0AtanH0 : Rat := ((1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499 : Rat) / (495 * 2 ^ 400))
def q11EdgeS000G031082E0AtanH1 : Rat := ((352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189 : Rat) / (495 * 2 ^ 320))
def q11EdgeS000G031082E0AtanH2 : Rat := ((174851810682674467082688571553409271396428910220061653786006895891654690259 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G031082E0AtanH3 : Rat := ((144629172772871181207121186553774142491645285241919 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G031082E0AtanH4 : Rat := ((13292429893083573837945335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G031082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G031082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G031082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G031082E0AtanP1 : Rat := ((639346964149675980289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G031082E0AtanP2 : Rat := ((408764540567407063185394884267473116523521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G031082E0AtanP3 : Rat := ((261342368063808776516547748862716843251231128332855929400877569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G031082E0AtanP4 : Rat := ((167088449625283374673408524524568473465441839559365392951181186195933042596946237441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G031082E0AtanP5 : Rat := ((106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G031082E0AtanP6 : Rat := ((68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G031082E0AtanH6_exact : hsum (-q11EdgeS000G031082E0AtanDown ^ 2) 6 0 = q11EdgeS000G031082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge8 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (-639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G031082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G031082E0AtanH5_exact : hsum (-q11EdgeS000G031082E0AtanDown ^ 2) 5 1 = q11EdgeS000G031082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge8 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (-639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-639346964149675980289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH6)) = q11EdgeS000G031082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E0AtanDown ^ 2) 5 0 q11EdgeS000G031082E0AtanH6 q11EdgeS000G031082E0AtanH5 q11EdgeS000G031082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b9e5f8f6d7ede58 : q11EdgeS000G031082E0AtanH4 = N3.frac (13292429893083573837945335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanH4_exact : hsum (-q11EdgeS000G031082E0AtanDown ^ 2) 4 2 = q11EdgeS000G031082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge8 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (-639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E0AtanH4 = N3.frac (13292429893083573837945335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b9e5f8f6d7ede58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-639346964149675980289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-639346964149675980289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH5) = N3.frac (-639346964149675980289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-639346964149675980289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292429893083573837945335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH5)) = N3.frac (13292429893083573837945335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292429893083573837945335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292429893083573837945335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH5)) = q11EdgeS000G031082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E0AtanDown ^ 2) 4 1 q11EdgeS000G031082E0AtanH5 q11EdgeS000G031082E0AtanH4 q11EdgeS000G031082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e7e0a1003218c527 : q11EdgeS000G031082E0AtanH3 = N3.frac (144629172772871181207121186553774142491645285241919) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanH3_exact : hsum (-q11EdgeS000G031082E0AtanDown ^ 2) 3 3 = q11EdgeS000G031082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge8 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (-639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E0AtanH3 = N3.frac (144629172772871181207121186553774142491645285241919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7e0a1003218c527
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E0AtanH4 = N3.frac (13292429893083573837945335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b9e5f8f6d7ede58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-639346964149675980289 : Int) * (13292429893083573837945335 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-8498474698315385006230269305410922041719501815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH4) = N3.frac (-8498474698315385006230269305410922041719501815) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-8498474698315385006230269305410922041719501815 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144629172772871181207121186553774142491645285241919 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH4)) = N3.frac (144629172772871181207121186553774142491645285241919) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144629172772871181207121186553774142491645285241919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144629172772871181207121186553774142491645285241919 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH4)) = q11EdgeS000G031082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E0AtanDown ^ 2) 3 2 q11EdgeS000G031082E0AtanH4 q11EdgeS000G031082E0AtanH3 q11EdgeS000G031082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c8a9df5b336e9ec : q11EdgeS000G031082E0AtanH2 = N3.frac (174851810682674467082688571553409271396428910220061653786006895891654690259) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanH2_exact : hsum (-q11EdgeS000G031082E0AtanDown ^ 2) 2 4 = q11EdgeS000G031082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge8 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (-639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E0AtanH2 = N3.frac (174851810682674467082688571553409271396428910220061653786006895891654690259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c8a9df5b336e9ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E0AtanH3 = N3.frac (144629172772871181207121186553774142491645285241919) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7e0a1003218c527
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-639346964149675980289 : Int) * (144629172772871181207121186553774142491645285241919 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-13209746077116309211576204027932334098399114124924613606423607262933513 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH3) = N3.frac (-13209746077116309211576204027932334098399114124924613606423607262933513) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-13209746077116309211576204027932334098399114124924613606423607262933513 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174851810682674467082688571553409271396428910220061653786006895891654690259 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH3)) = N3.frac (174851810682674467082688571553409271396428910220061653786006895891654690259) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174851810682674467082688571553409271396428910220061653786006895891654690259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174851810682674467082688571553409271396428910220061653786006895891654690259 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH3)) = q11EdgeS000G031082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E0AtanDown ^ 2) 2 3 q11EdgeS000G031082E0AtanH3 q11EdgeS000G031082E0AtanH2 q11EdgeS000G031082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cadfd51ec2c499d0 : q11EdgeS000G031082E0AtanH1 = N3.frac (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanH1_exact : hsum (-q11EdgeS000G031082E0AtanDown ^ 2) 1 5 = q11EdgeS000G031082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge8 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (-639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E0AtanH1 = N3.frac (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cadfd51ec2c499d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E0AtanH2 = N3.frac (174851810682674467082688571553409271396428910220061653786006895891654690259) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c8a9df5b336e9ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-639346964149675980289 : Int) * (174851810682674467082688571553409271396428910220061653786006895891654690259 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-111790974336041804098870818349041055485712516407306735311990313315832609526949406174800484304851 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH2) = N3.frac (-111790974336041804098870818349041055485712516407306735311990313315832609526949406174800484304851) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-111790974336041804098870818349041055485712516407306735311990313315832609526949406174800484304851 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH2)) = N3.frac (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH2)) = q11EdgeS000G031082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E0AtanDown ^ 2) 1 4 q11EdgeS000G031082E0AtanH2 q11EdgeS000G031082E0AtanH1 q11EdgeS000G031082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7c6b9e225af48332 : q11EdgeS000G031082E0AtanH0 = N3.frac (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanH0_exact : hsum (-q11EdgeS000G031082E0AtanDown ^ 2) 0 6 = q11EdgeS000G031082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge8 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (-639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G031082E0AtanH0 = N3.frac (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c6b9e225af48332
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G031082E0AtanH1 = N3.frac (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cadfd51ec2c499d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-639346964149675980289 : Int) * (352326069952614121791079710699627057853960533672440400305949874977350422144278741347613943860230189 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-225258603214990212532181361775029567525887224490294999885093833841669184218594899356651137655171805636701562339766744621 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH1) = N3.frac (-225258603214990212532181361775029567525887224490294999885093833841669184218594899356651137655171805636701562339766744621) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-225258603214990212532181361775029567525887224490294999885093833841669184218594899356651137655171805636701562339766744621 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH1)) = N3.frac (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G031082E0AtanDown ^ 2)) * q11EdgeS000G031082E0AtanH1)) = q11EdgeS000G031082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G031082E0AtanDown ^ 2) 0 5 q11EdgeS000G031082E0AtanH1 q11EdgeS000G031082E0AtanH0 q11EdgeS000G031082E0AtanH1_exact hBridge33
theorem q11EdgeS000G031082E0AtanP0_exact : (q11EdgeS000G031082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G031082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G031082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a755fae7044ccbcb : q11EdgeS000G031082E0AtanP1 = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanP1_exact : (q11EdgeS000G031082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G031082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G031082E0AtanP1 = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a755fae7044ccbcb
  have hBridge2 : q11EdgeS000G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge10 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (639346964149675980289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0AtanP0 * (q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (639346964149675980289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (639346964149675980289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E0AtanP0 * (q11EdgeS000G031082E0AtanDown ^ 2)) = q11EdgeS000G031082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0AtanDown ^ 2) 0 q11EdgeS000G031082E0AtanP0 q11EdgeS000G031082E0AtanP1 q11EdgeS000G031082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_aa801166bac61bf9 : q11EdgeS000G031082E0AtanP2 = N3.frac (408764540567407063185394884267473116523521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanP2_exact : (q11EdgeS000G031082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G031082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G031082E0AtanP2 = N3.frac (408764540567407063185394884267473116523521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa801166bac61bf9
  have hBridge2 : q11EdgeS000G031082E0AtanP1 = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a755fae7044ccbcb
  have hBridge3 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge10 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (639346964149675980289 : Int) * (639346964149675980289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (408764540567407063185394884267473116523521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0AtanP1 * (q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (408764540567407063185394884267473116523521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (408764540567407063185394884267473116523521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (408764540567407063185394884267473116523521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E0AtanP1 * (q11EdgeS000G031082E0AtanDown ^ 2)) = q11EdgeS000G031082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0AtanDown ^ 2) 1 q11EdgeS000G031082E0AtanP1 q11EdgeS000G031082E0AtanP2 q11EdgeS000G031082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9bf5080b1ad0d7c1 : q11EdgeS000G031082E0AtanP3 = N3.frac (261342368063808776516547748862716843251231128332855929400877569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanP3_exact : (q11EdgeS000G031082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G031082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G031082E0AtanP3 = N3.frac (261342368063808776516547748862716843251231128332855929400877569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9bf5080b1ad0d7c1
  have hBridge2 : q11EdgeS000G031082E0AtanP2 = N3.frac (408764540567407063185394884267473116523521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa801166bac61bf9
  have hBridge3 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge10 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (408764540567407063185394884267473116523521 : Int) * (639346964149675980289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (261342368063808776516547748862716843251231128332855929400877569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0AtanP2 * (q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (261342368063808776516547748862716843251231128332855929400877569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261342368063808776516547748862716843251231128332855929400877569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (261342368063808776516547748862716843251231128332855929400877569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E0AtanP2 * (q11EdgeS000G031082E0AtanDown ^ 2)) = q11EdgeS000G031082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0AtanDown ^ 2) 2 q11EdgeS000G031082E0AtanP2 q11EdgeS000G031082E0AtanP3 q11EdgeS000G031082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ce37efb6d46126fe : q11EdgeS000G031082E0AtanP4 = N3.frac (167088449625283374673408524524568473465441839559365392951181186195933042596946237441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanP4_exact : (q11EdgeS000G031082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G031082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G031082E0AtanP4 = N3.frac (167088449625283374673408524524568473465441839559365392951181186195933042596946237441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce37efb6d46126fe
  have hBridge2 : q11EdgeS000G031082E0AtanP3 = N3.frac (261342368063808776516547748862716843251231128332855929400877569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9bf5080b1ad0d7c1
  have hBridge3 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge10 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (261342368063808776516547748862716843251231128332855929400877569 : Int) * (639346964149675980289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (167088449625283374673408524524568473465441839559365392951181186195933042596946237441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0AtanP3 * (q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (167088449625283374673408524524568473465441839559365392951181186195933042596946237441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167088449625283374673408524524568473465441839559365392951181186195933042596946237441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (167088449625283374673408524524568473465441839559365392951181186195933042596946237441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E0AtanP3 * (q11EdgeS000G031082E0AtanDown ^ 2)) = q11EdgeS000G031082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0AtanDown ^ 2) 3 q11EdgeS000G031082E0AtanP3 q11EdgeS000G031082E0AtanP4 q11EdgeS000G031082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_47c8142f564dbf6f : q11EdgeS000G031082E0AtanP5 = N3.frac (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanP5_exact : (q11EdgeS000G031082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G031082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G031082E0AtanP5 = N3.frac (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47c8142f564dbf6f
  have hBridge2 : q11EdgeS000G031082E0AtanP4 = N3.frac (167088449625283374673408524524568473465441839559365392951181186195933042596946237441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ce37efb6d46126fe
  have hBridge3 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge10 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167088449625283374673408524524568473465441839559365392951181186195933042596946237441 : Int) * (639346964149675980289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0AtanP4 * (q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E0AtanP4 * (q11EdgeS000G031082E0AtanDown ^ 2)) = q11EdgeS000G031082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0AtanDown ^ 2) 4 q11EdgeS000G031082E0AtanP4 q11EdgeS000G031082E0AtanP5 q11EdgeS000G031082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_225405ddd698b41a : q11EdgeS000G031082E0AtanP6 = N3.frac (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanP6_exact : (q11EdgeS000G031082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G031082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G031082E0AtanP6 = N3.frac (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_225405ddd698b41a
  have hBridge2 : q11EdgeS000G031082E0AtanP5 = N3.frac (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_47c8142f564dbf6f
  have hBridge3 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25285311233 : Int) * (25285311233 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (639346964149675980289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G031082E0AtanDown ^ 2) = (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanDown) := pow_two q11EdgeS000G031082E0AtanDown
  have hBridge10 : (q11EdgeS000G031082E0AtanDown ^ 2) = N3.frac (639346964149675980289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (106827493012400990729751715510158893049428682971499654050568166608998234695970365554830801530811829800449 : Int) * (639346964149675980289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G031082E0AtanP5 * (q11EdgeS000G031082E0AtanDown ^ 2)) = N3.frac (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G031082E0AtanP5 * (q11EdgeS000G031082E0AtanDown ^ 2)) = q11EdgeS000G031082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G031082E0AtanDown ^ 2) 5 q11EdgeS000G031082E0AtanP5 q11EdgeS000G031082E0AtanP6 q11EdgeS000G031082E0AtanP5_exact hBridge19
def q11EdgeS000G031082E0AtanSeries : QI := ⟨((39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Rat) / (495 * 2 ^ 520)), ((39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS000G031082E0AtanShifted : QI := ⟨((39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Rat) / (495 * 2 ^ 520)), ((39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Rat) / (495 * 2 ^ 520))⟩
def q11EdgeS000G031082E0AtanPositive : QI := ⟨((50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377 : Rat) / (9441375732421875 * 2 ^ 520)), ((50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239 : Rat) / (9441375732421875 * 2 ^ 520))⟩
def q11EdgeS000G031082E0AtanValue : QI := ⟨((1701827970955 : Rat) / 1099511627776), ((1701827970957 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_47d2921e7b7f36ea : q11EdgeS000G031082E0AtanSeries.lo = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_560accd94ede230d : q11EdgeS000G031082E0AtanSeries.hi = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanSeries_exact : atser q11EdgeS000G031082E0AtanRatio = q11EdgeS000G031082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G031082E0AtanRatio q11EdgeS000G031082E0AtanDown q11EdgeS000G031082E0AtanUp q11EdgeS000G031082E0AtanH0 q11EdgeS000G031082E0AtanP6 q11EdgeS000G031082E0AtanSeries
    q11EdgeS000G031082E0AtanDown_exact q11EdgeS000G031082E0AtanUp_exact q11EdgeS000G031082E0AtanH0_exact q11EdgeS000G031082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E0AtanDown = N3.frac (25285311233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G031082E0AtanUp = N3.frac (12642655617) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G031082E0AtanH0 = N3.frac (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7c6b9e225af48332
  have hBridge7 : q11EdgeS000G031082E0AtanP6 = N3.frac (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_225405ddd698b41a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25285311233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25285311233 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G031082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (25285311233 : Int) * (1277988431049804761667147808779715848225678480225975343851291287653778903714117796442317798736013054755135368564170242476499 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (32314335231267674322639220296409085159688871195104222740264093077267129928981008139068145672935544095034668399191208913415353903213267 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanH0) = N3.frac (32314335231267674322639220296409085159688871195104222740264093077267129928981008139068145672935544095034668399191208913415353903213267) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25285311233 : Int) * (68299833345199297512106319706242188925315408447671148999434471964952356348847403997841104834924075436857656450216027327349761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1726982543295395764006570879158534879851785895289882396485417164622833398297330130909500795831636335345716282862702221056871879933165313 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanP6) = N3.frac (1726982543295395764006570879158534879851785895289882396485417164622833398297330130909500795831636335345716282862702221056871879933165313) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1726982543295395764006570879158534879851785895289882396485417164622833398297330130909500795831636335345716282862702221056871879933165313 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (132844811022722751077428529166041144603983530406914030498878243432525646022871548531500061217818179641978175604823247773605529225628101 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanP6) / (13 : Rat)) = N3.frac (132844811022722751077428529166041144603983530406914030498878243432525646022871548531500061217818179641978175604823247773605529225628101) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((32314335231267674322639220296409085159688871195104222740264093077267129928981008139068145672935544095034668399191208913415353903213267 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (132844811022722751077428529166041144603983530406914030498878243432525646022871548531500061217818179641978175604823247773605529225628101 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanH0) - ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanP6) / (13 : Rat))) = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((32314335231267674322639220296409085159688871195104222740264093077267129928981008139068145672935544095034668399191208913415353903213267 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (132844811022722751077428529166041144603983530406914030498878243432525646022871548531500061217818179641978175604823247773605529225628101 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (39065634204762160783160405457914458450750966726496282754578914419113273444038272269000192538177054104106127319291137698587532995522500681378254936973675946987 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanH0) + ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanP6) / (13 : Rat))) = N3.frac (39065634204762160783160405457914458450750966726496282754578914419113273444038272269000192538177054104106127319291137698587532995522500681378254936973675946987) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12642655617 : Int) * 1099511627776 - (25285311233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G031082E0AtanUp - q11EdgeS000G031082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((39065634204762160783160405457914458450750966726496282754578914419113273444038272269000192538177054104106127319291137698587532995522500681378254936973675946987 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 520 : Nat) : Int)) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * ((495 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanH0) + ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G031082E0AtanUp - q11EdgeS000G031082E0AtanDown)) = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G031082E0AtanSeries.lo = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47d2921e7b7f36ea
  have hBridge52 : q11EdgeS000G031082E0AtanSeries.hi = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_560accd94ede230d
  have hInt53 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanH0) - ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanP6) / (13 : Rat))) = q11EdgeS000G031082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanH0) + ((q11EdgeS000G031082E0AtanDown * q11EdgeS000G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G031082E0AtanUp - q11EdgeS000G031082E0AtanDown)) = q11EdgeS000G031082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3836fb82bde2d6ee : q11EdgeS000G031082E0AtanShifted.lo = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8de62e30630d4934 : q11EdgeS000G031082E0AtanShifted.hi = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanShifted_exact : atanS q11EdgeS000G031082E0AtanReduced = q11EdgeS000G031082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G031082E0AtanReduced q11EdgeS000G031082E0AtanRatio q11EdgeS000G031082E0AtanIndex q11EdgeS000G031082E0AtanSeries q11EdgeS000G031082E0AtanShifted
    q11EdgeS000G031082E0AtanIndex_exact q11EdgeS000G031082E0AtanRatio_exact q11EdgeS000G031082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E0AtanSeries.lo = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47d2921e7b7f36ea
  have hBridge5 : q11EdgeS000G031082E0AtanSeries.hi = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_560accd94ede230d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * 1) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * 1 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G031082E0AtanSeries.lo) = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 520 : Nat) : Int) + (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * 1) * (((495 * 2 ^ 520 : Nat) : Int) : Int) = (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * 1 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G031082E0AtanSeries.hi) = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G031082E0AtanShifted.lo = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3836fb82bde2d6ee
  have hBridge17 : q11EdgeS000G031082E0AtanShifted.hi = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de62e30630d4934
  have hInt18 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G031082E0AtanSeries.lo) = q11EdgeS000G031082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * ((495 * 2 ^ 520 : Nat) : Int) = (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G031082E0AtanSeries.hi) = q11EdgeS000G031082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G031082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_54e03ae141a91f39 : q11EdgeS000G031082E0AtanPositive.lo = N3.frac (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a979cdb556d57af1 : q11EdgeS000G031082E0AtanPositive.hi = N3.frac (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G031082E0AtanPositive_exact : atanP q11EdgeS000G031082E0AtanMagnitude = q11EdgeS000G031082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G031082E0AtanMagnitude q11EdgeS000G031082E0AtanReduced q11EdgeS000G031082E0AtanShifted q11EdgeS000G031082E0AtanPositive
    q11EdgeS000G031082E0AtanReduced_exact q11EdgeS000G031082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E0AtanMagnitude = N3.frac (12031561459299896169049) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (1 : Int) * 276688093550000000000 < (12031561459299896169049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11754873365749896169048 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G031082E0AtanShifted.lo = N3.frac (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3836fb82bde2d6ee
  have hBridge24 : q11EdgeS000G031082E0AtanShifted.hi = N3.frac (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107) (((495 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8de62e30630d4934
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 520 : Nat) : Int) - (39065634206307426315566821612448349079498584047841838835198075138788556139052831279715976520136605625122555845015252029492629273855747429339502638200289584107 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377 : Int) * 100000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082E0AtanShifted.hi) = N3.frac (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 520 : Nat) : Int) - (39065634204762160783028889095001962927184312482621902021420970724010428553844382808001992148614411271059942258685497700741974601673725666082385463040304126997 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239 : Int) * 200000000000000000000 * ((495 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082E0AtanShifted.lo) = N3.frac (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G031082E0AtanPositive.lo = N3.frac (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54e03ae141a91f39
  have hBridge46 : q11EdgeS000G031082E0AtanPositive.hi = N3.frac (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a979cdb556d57af1
  have hInt47 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G031082E0AtanShifted.hi) = q11EdgeS000G031082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G031082E0AtanShifted.lo) = q11EdgeS000G031082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G031082E0AtanValue_exact : atanI q11EdgeS000G031082E0AtanArgument = q11EdgeS000G031082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G031082E0AtanArgument q11EdgeS000G031082E0AtanMagnitude q11EdgeS000G031082E0AtanPositive q11EdgeS000G031082E0AtanValue
    q11EdgeS000G031082E0AtanMagnitude_exact q11EdgeS000G031082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E0AtanArgument = N3.frac (12031561459299896169049) (276688093550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (276688093550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276688093549999999999 rfl
  have hInt7 : (0 : Int) * 276688093550000000000 ≤ (12031561459299896169049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031561459299896169049 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G031082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G031082E0AtanPositive.lo = N3.frac (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_54e03ae141a91f39
  have hBridge10 : q11EdgeS000G031082E0AtanPositive.hi = N3.frac (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a979cdb556d57af1
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1701827970955 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) ≤ (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17110282589298944187725095313803031260382588359494494429771208660059016947474794776745183264051234956420137613210482795812611830853718065847926809269859316045195041205911552 rfl
  have hInt13 : (50158998596243379298140300447357739617797935040371492593290385062270301450375141846877519804319683469591829030189694442027830990461866651402169051115068516269778457459365377 : Int) * 1099511627776 < ((1701827970955 : Int)+1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15296284428872860325405482684790200346562167896331846986113375884092707636931483316599190649975216199373640559652361907178639008950547325380025613864963083954804958794088447 rfl
  have hBridge14 : (rdn q11EdgeS000G031082E0AtanPositive.lo) = N3.frac (1701827970955) 1099511627776 := root129_rdn_cert (1701827970955 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1701827970957 : Int)-1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) < (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17110282770214028486782330195488916973243923003770979675250321002447894332016542405056858354769977048326606883965435624667501486510397991628686867311281317207455529869246463 rfl
  have hInt17 : (50158998596272852899310518335653066149677443512891999660401362818745854353156325032501758658937313354665763225548892141394115529828187820780031135223604946701679633149258239 : Int) * 1099511627776 ≤ (1701827970957 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15296284247957776026348247803104314633700833252055361740634263541703830252389735688287515559256474107467171288897409078323749353293867399599265555823541082792544470130753536 rfl
  have hBridge18 : (rup q11EdgeS000G031082E0AtanPositive.hi) = N3.frac (1701827970957) 1099511627776 := root129_rup_cert (1701827970957 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G031082E0AtanValue.lo = N3.frac (1701827970955) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G031082E0AtanValue.hi = N3.frac (1701827970957) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701827970955 : Int) * 1099511627776 = (1701827970955 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G031082E0AtanPositive.lo) = q11EdgeS000G031082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701827970957 : Int) * 1099511627776 = (1701827970957 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G031082E0AtanPositive.hi) = q11EdgeS000G031082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G031082E0 : EV := ⟨⟨((-114533770755 : Rat) / 549755813888), ((-114533770625 : Rat) / 549755813888)⟩, ⟨((1930249819779 : Rat) / 2199023255552), ((965124909997 : Rat) / 1099511627776)⟩, ⟨((1701827970955 : Rat) / 1099511627776), ((1701827970957 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G031082E0AtU_exact : edge q11EdgeS000G031082E0U q11EdgeS000G031082Y = q11EdgeS000G031082E0 := by
  refine q11Edge082_exact q11EdgeS000G031082E0U q11EdgeS000G031082Y q11EdgeS000G031082E0LogArgument q11EdgeS000G031082E0AtanArgument q11EdgeS000G031082E0LogValue q11EdgeS000G031082E0AtanValue q11EdgeS000G031082E0
    q11EdgeS000G031082E0LogArgument_exact q11EdgeS000G031082E0AtanArgument_exact q11EdgeS000G031082E0LogValue_exact q11EdgeS000G031082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G031082E0U = N3.frac (12031561459299896169049) (5002919711718401005000) := rfl
  have hBridge5 : q11EdgeS000G031082Y = N3.frac (55337618710000000) (1000583942343680201) := rfl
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
  have hInt17 : 0 < (5002919711718401005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002919711718401004999 rfl
  have hInt18 : (0 : Int) * 5002919711718401005000 ≤ (12031561459299896169049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12031561459299896169049 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G031082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000583942343680201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000583942343680200 rfl
  have hInt22 : (0 : Int) * 1000583942343680201 ≤ (55337618710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55337618710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G031082E0LogValue.lo = N3.frac (1930249819779) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G031082E0LogValue.hi = N3.frac (965124909997) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930249819779 : Int) * (2199023255552 : Int) = (1930249819779 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.lo) = N3.frac (1930249819779) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965124909997 : Int) * (1099511627776 : Int) = (965124909997 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.hi) = N3.frac (965124909997) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G031082E0AtanValue.lo = N3.frac (1701827970955) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G031082E0AtanValue.hi = N3.frac (1701827970957) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930249819779 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-268773435773 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.lo) - (1 : Rat)) = N3.frac (-268773435773) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12031561459299896169049 : Int) * (-268773435773 : Int) * (11001536791728271502278928629760000 : Int) = (-3233764111130042796537460151989877 : Int) * 5002919711718401005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3233764111130042796537460151989877) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (55337618710000000 : Int) * (1701827970955 : Int) * (8594950618537712111155412992 : Int) = (735743026302505816937890625 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.lo) = N3.frac (735743026302505816937890625) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11001536791728271502278928629760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3233764111130042796537460151989877 : Int) * 8594950618537712111155412992 + (735743026302505816937890625 : Int) * 11001536791728271502278928629760000) * (11001536791728271502278928629760000 : Int) = (-2292013037462835350856960151989877 : Int) * 11001536791728271502278928629760000 * 8594950618537712111155412992 := rfl
  have hBridge57 : ((q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.lo)) = N3.frac (-2292013037462835350856960151989877) (11001536791728271502278928629760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965124909997 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134386717779 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.hi) - (1 : Rat)) = N3.frac (-134386717779) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5002919711718401005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12031561459299896169049 : Int) * (-134386717779 : Int) * (5500768395864135751139464314880000 : Int) = (-1616882054271628541393991237822171 : Int) * 5002919711718401005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1616882054271628541393991237822171) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000583942343680201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (55337618710000000 : Int) * (1701827970957 : Int) * (8594950618537712111155412992 : Int) = (735743026303370467230234375 : Int) * 1000583942343680201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.hi) = N3.frac (735743026303370467230234375) (8594950618537712111155412992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8594950618537712111155412992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5500768395864135751139464314880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1616882054271628541393991237822171 : Int) * 8594950618537712111155412992 + (735743026303370467230234375 : Int) * 5500768395864135751139464314880000) * (5500768395864135751139464314880000 : Int) = (-1146006517437471442366641237822171 : Int) * 5500768395864135751139464314880000 * 8594950618537712111155412992 := rfl
  have hBridge77 : ((q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.hi)) = N3.frac (-1146006517437471442366641237822171) (5500768395864135751139464314880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11001536791728271502278928629760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-229067541510 : Int) * 11001536791728271502278928629760000 ≤ (-2292013037462835350856960151989877 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8431891263816210242318195593576448 rfl
  have hInt80 : (-2292013037462835350856960151989877 : Int) * 1099511627776 < ((-229067541510 : Int)+1) * 11001536791728271502278928629760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2569645527912061259960733036183551 rfl
  have hBridge81 : (rdn ((q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.lo))) = N3.frac (-229067541510) 1099511627776 := root129_rdn_cert (-229067541510 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5500768395864135751139464314880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-229067541250 : Int)-1) * 5500768395864135751139464314880000 < (-1146006517437471442366641237822171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225860071542835003154079682658303 rfl
  have hInt84 : (-1146006517437471442366641237822171 : Int) * 1099511627776 ≤ (-229067541250 : Int) * 5500768395864135751139464314880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3274908324321300747985384632221696 rfl
  have hBridge85 : (rup ((q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.hi))) = N3.frac (-229067541250) 1099511627776 := root129_rup_cert (-229067541250 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G031082E0.g.lo = N3.frac (-114533770755) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-229067541510 : Int) * 549755813888 = (-114533770755 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.lo))) = q11EdgeS000G031082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G031082E0.g.hi = N3.frac (-114533770625) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-229067541250 : Int) * 549755813888 = (-114533770625 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G031082Y * q11EdgeS000G031082E0AtanValue.hi))) = q11EdgeS000G031082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G031082E0.l.lo = N3.frac (1930249819779) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930249819779 : Int) * 2199023255552 = (1930249819779 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.lo) = q11EdgeS000G031082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G031082E0.l.hi = N3.frac (965124909997) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965124909997 : Int) * 1099511627776 = (965124909997 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G031082E0LogValue.hi) = q11EdgeS000G031082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G031082E0.a.lo = N3.frac (1701827970955) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1701827970955 : Int) * 1099511627776 = (1701827970955 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G031082E0AtanValue.lo = q11EdgeS000G031082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G031082E0.a.hi = N3.frac (1701827970957) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1701827970957 : Int) * 1099511627776 = (1701827970957 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G031082E0AtanValue.hi = q11EdgeS000G031082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G031082E0_exact : edge (q11EdgeS000G031082X) q11EdgeS000G031082Y = q11EdgeS000G031082E0 := by
  rw [q11EdgeS000G031082E0U_exact]
  exact q11EdgeS000G031082E0AtU_exact

end Li2Lean.P0.Q11Data
end
