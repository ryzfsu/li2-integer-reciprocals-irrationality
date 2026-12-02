/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G031.Coordinates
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
def q11EdgeS003G031082E0U : Rat := ((3000807624632163777721 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082E0LogArgument : Rat := ((9318740671575744966683892331670485895953841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082E0AtanArgument : Rat := ((3000807624632163777721 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082E0U_exact : q11EdgeS003G031082X = q11EdgeS003G031082E0U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082E0U = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3000807624632163777721 : Int) * 1297885322022877645000 = (3000807624632163777721 : Int) * 1297885322022877645000 := rfl
  have hBridge6 : q11EdgeS003G031082X = q11EdgeS003G031082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G031082E0LogArgument_exact : q11EdgeS003G031082E0U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082E0LogArgument := by
  have hBridge1 : q11EdgeS003G031082E0U = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3000807624632163777721 : Int) * (3000807624632163777721 : Int) * (1684506309122428803295376766640746025000000 : Int) = (9004846400050529144003267331670485895953841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082E0U * q11EdgeS003G031082E0U) = N3.frac (9004846400050529144003267331670485895953841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0U ^ 2) = (q11EdgeS003G031082E0U * q11EdgeS003G031082E0U) := pow_two q11EdgeS003G031082E0U
  have hBridge8 : (q11EdgeS003G031082E0U ^ 2) = N3.frac (9004846400050529144003267331670485895953841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9004846400050529144003267331670485895953841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (9318740671575744966683892331670485895953841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082E0U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (9318740671575744966683892331670485895953841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082E0LogArgument = N3.frac (9318740671575744966683892331670485895953841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9318740671575744966683892331670485895953841 : Int) * 1684506309122428803295376766640746025000000 = (9318740671575744966683892331670485895953841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082E0U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082E0AtanArgument_exact : q11EdgeS003G031082E0U / q11EdgeS003G031082Y = q11EdgeS003G031082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G031082E0U = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3000807624632163777721 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (3000807624632163777721 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082E0U / q11EdgeS003G031082Y) = N3.frac (3000807624632163777721) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082E0AtanArgument = N3.frac (3000807624632163777721) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3000807624632163777721 : Int) * 560262680825000000000 = (3000807624632163777721 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082E0U / q11EdgeS003G031082Y) = q11EdgeS003G031082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082E0LogK : Int := 3
def q11EdgeS003G031082E0LogDown : Rat := ((190079128621 : Rat) / 274877906944)
def q11EdgeS003G031082E0LogUp : Rat := ((760316514485 : Rat) / 1099511627776)
def q11EdgeS003G031082E0LogY : Rat := ((-84798778323 : Rat) / 464957035565)
theorem q11EdgeS003G031082E0LogK_exact : logRed q11EdgeS003G031082E0LogArgument = q11EdgeS003G031082E0LogK := by
  have hBridge1 : q11EdgeS003G031082E0LogArgument = N3.frac (9318740671575744966683892331670485895953841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-760668355607708831129568690885806815352239 : Int) * 9318740671575744966683892331670485895953841 + (4208040720651888513159738224401362255872772 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082E0LogArgument.num = (9318740671575744966683892331670485895953841 : Int) ∧ q11EdgeS003G031082E0LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (-760668355607708831129568690885806815352239) (4208040720651888513159738224401362255872772) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9318740671575744966683892331670485895953841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9318740671575744966683892331670485895953841 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9318740671575744966683892331670485895953841 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6738025236489715213181507066562984100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9318740671575744966683892331670485895953841 : Int) * 1 * (6738025236489715213181507066562984100000000 : Int) = (9318740671575744966683892331670485895953841 : Int) * 1684506309122428803295376766640746025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082E0LogArgument / pow2z (2 : Int)) = N3.frac (9318740671575744966683892331670485895953841) (6738025236489715213181507066562984100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6738025236489715213181507066562984100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6738025236489715213181507066562984099999999 rfl
  have hInt41 : (4 : Int) * 6738025236489715213181507066562984100000000 < (9318740671575744966683892331670485895953841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004121068768374047325648728759521287861522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G031082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G031082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9318740671575744966683892331670485895953841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G031082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G031082E0LogDown_exact : rdn (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK) = q11EdgeS003G031082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogArgument = N3.frac (9318740671575744966683892331670485895953841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13476050472979430426363014133125968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9318740671575744966683892331670485895953841 : Int) * 1 * (13476050472979430426363014133125968200000000 : Int) = (9318740671575744966683892331670485895953841 : Int) * 1684506309122428803295376766640746025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK) = N3.frac (9318740671575744966683892331670485895953841) (13476050472979430426363014133125968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13476050472979430426363014133125968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (760316514484 : Int) * 13476050472979430426363014133125968200000000 ≤ (9318740671575744966683892331670485895953841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 482598798540415843773119585234081269487616 rfl
  have hInt18 : (9318740671575744966683892331670485895953841 : Int) * 1099511627776 < ((760316514484 : Int)+1) * 13476050472979430426363014133125968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12993451674439014582589894547891886930512383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK)) = N3.frac (760316514484) 1099511627776 := root129_rdn_cert (760316514484 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082E0LogDown = N3.frac (190079128621) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760316514484 : Int) * 274877906944 = (190079128621 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK)) = q11EdgeS003G031082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082E0LogUp_exact : rup (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK) = q11EdgeS003G031082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G031082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G031082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogArgument = N3.frac (9318740671575744966683892331670485895953841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13476050472979430426363014133125968200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9318740671575744966683892331670485895953841 : Int) * 1 * (13476050472979430426363014133125968200000000 : Int) = (9318740671575744966683892331670485895953841 : Int) * 1684506309122428803295376766640746025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK) = N3.frac (9318740671575744966683892331670485895953841) (13476050472979430426363014133125968200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13476050472979430426363014133125968200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((760316514485 : Int)-1) * 13476050472979430426363014133125968200000000 < (9318740671575744966683892331670485895953841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482598798540415843773119585234081269487615 rfl
  have hInt18 : (9318740671575744966683892331670485895953841 : Int) * 1099511627776 ≤ (760316514485 : Int) * 13476050472979430426363014133125968200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12993451674439014582589894547891886930512384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK)) = N3.frac (760316514485) 1099511627776 := root129_rup_cert (760316514485 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082E0LogUp = N3.frac (760316514485) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (760316514485 : Int) * 1099511627776 = (760316514485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082E0LogArgument / pow2z q11EdgeS003G031082E0LogK)) = q11EdgeS003G031082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082E0LogY_exact : logCoordinate q11EdgeS003G031082E0LogDown = q11EdgeS003G031082E0LogY := by
  have hBridge1 : q11EdgeS003G031082E0LogDown = N3.frac (190079128621) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((190079128621 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-84798778323 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082E0LogDown - (1 : Rat)) = N3.frac (-84798778323) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((190079128621 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (464957035565 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082E0LogDown + (1 : Rat)) = N3.frac (464957035565) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-84798778323 : Int) * 274877906944 * (464957035565 : Int) = (-84798778323 : Int) * 274877906944 * (464957035565 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082E0LogDown - (1 : Rat)) / (q11EdgeS003G031082E0LogDown + (1 : Rat))) = N3.frac (-84798778323) (464957035565) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082E0LogDown = ((q11EdgeS003G031082E0LogDown - (1 : Rat)) / (q11EdgeS003G031082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082E0LogDown = N3.frac (-84798778323) (464957035565) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt23 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-84798778323 : Int) * 464957035565 = (-84798778323 : Int) * 464957035565 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082E0LogDown = q11EdgeS003G031082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082E0LogH0 : Rat := ((5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924 : Rat) / 5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875)
def q11EdgeS003G031082E0LogH1 : Rat := ((24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043 : Rat) / 72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625)
def q11EdgeS003G031082E0LogH2 : Rat := ((22770106187959008206757785934016124233733478204897096294127071252492064 : Rat) / 111139804187119279742309995474525850727827365773325491634624622573421875)
def q11EdgeS003G031082E0LogH3 : Rat := ((527757709937101502264230491064265281088195102887 : Rat) / 3598669970870171794883953054423833557055611748125)
def q11EdgeS003G031082E0LogH4 : Rat := ((2442752989380979075792436 : Rat) / 21402319447217874812053275)
def q11EdgeS003G031082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082E0LogP1 : Rat := ((7190832805073294692329 : Rat) / 216185044921392674869225)
def q11EdgeS003G031082E0LogP2 : Rat := ((51708076430518267781068882217613602771444241 : Rat) / 46735973647664568764726663044465370870852100625)
def q11EdgeS003G031082E0LogP3 : Rat := ((371824132283807990664783929198124520876036093650864232351073927289 : Rat) / 10103618562465389067482726861320531884347942343029590148602238415765625)
def q11EdgeS003G031082E0LogP4 : Rat := ((2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081 : Rat) / 2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625)
def q11EdgeS003G031082E0LogP5 : Rat := ((19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649 : Rat) / 472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625)
def q11EdgeS003G031082E0LogP6 : Rat := ((138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521 : Rat) / 102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625)
theorem q11EdgeS003G031082E0LogH6_exact : hsum (q11EdgeS003G031082E0LogY ^ 2) 6 0 = q11EdgeS003G031082E0LogH6 := by
  have hBridge1 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt2 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge6 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge8 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082E0LogH5_exact : hsum (q11EdgeS003G031082E0LogY ^ 2) 5 1 = q11EdgeS003G031082E0LogH5 := by
  have hBridge1 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt2 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge6 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge8 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7190832805073294692329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 216185044921392674869225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH6)) = q11EdgeS003G031082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 5 0 q11EdgeS003G031082E0LogH6 q11EdgeS003G031082E0LogH5 q11EdgeS003G031082E0LogH6_exact hBridge32
theorem q11EdgeS003G031082E0LogH4_exact : hsum (q11EdgeS003G031082E0LogY ^ 2) 4 2 = q11EdgeS003G031082E0LogH4 := by
  have hBridge1 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt2 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge6 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge8 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogH4 = N3.frac (2442752989380979075792436) (21402319447217874812053275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2378035494135319423561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7190832805073294692329 : Int) * (1 : Int) * (2378035494135319423561475 : Int) = (7190832805073294692329 : Int) * 216185044921392674869225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH5) = N3.frac (7190832805073294692329) (2378035494135319423561475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2378035494135319423561475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21402319447217874812053275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2378035494135319423561475 + (7190832805073294692329 : Int) * 9) * (21402319447217874812053275 : Int) = (2442752989380979075792436 : Int) * 9 * 2378035494135319423561475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH5)) = N3.frac (2442752989380979075792436) (21402319447217874812053275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21402319447217874812053275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21402319447217874812053275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2442752989380979075792436 : Int) * 21402319447217874812053275 = (2442752989380979075792436 : Int) * 21402319447217874812053275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH5)) = q11EdgeS003G031082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 4 1 q11EdgeS003G031082E0LogH5 q11EdgeS003G031082E0LogH4 q11EdgeS003G031082E0LogH5_exact hBridge32
theorem q11EdgeS003G031082E0LogH3_exact : hsum (q11EdgeS003G031082E0LogY ^ 2) 3 3 = q11EdgeS003G031082E0LogH3 := by
  have hBridge1 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt2 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge6 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge8 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogH3 = N3.frac (527757709937101502264230491064265281088195102887) (3598669970870171794883953054423833557055611748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E0LogH4 = N3.frac (2442752989380979075792436) (21402319447217874812053275) := rfl
  have hInt19 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21402319447217874812053275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (514095710124310256411993293489119079579373106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7190832805073294692329 : Int) * (2442752989380979075792436 : Int) * (514095710124310256411993293489119079579373106875 : Int) = (1951714258970177978891028225020885929831713716 : Int) * 216185044921392674869225 * 21402319447217874812053275 := rfl
  have hBridge23 : ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH4) = N3.frac (1951714258970177978891028225020885929831713716) (514095710124310256411993293489119079579373106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (514095710124310256411993293489119079579373106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3598669970870171794883953054423833557055611748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 514095710124310256411993293489119079579373106875 + (1951714258970177978891028225020885929831713716 : Int) * 7) * (3598669970870171794883953054423833557055611748125 : Int) = (527757709937101502264230491064265281088195102887 : Int) * 7 * 514095710124310256411993293489119079579373106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH4)) = N3.frac (527757709937101502264230491064265281088195102887) (3598669970870171794883953054423833557055611748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3598669970870171794883953054423833557055611748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3598669970870171794883953054423833557055611748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (527757709937101502264230491064265281088195102887 : Int) * 3598669970870171794883953054423833557055611748125 = (527757709937101502264230491064265281088195102887 : Int) * 3598669970870171794883953054423833557055611748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH4)) = q11EdgeS003G031082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 3 2 q11EdgeS003G031082E0LogH4 q11EdgeS003G031082E0LogH3 q11EdgeS003G031082E0LogH4_exact hBridge32
theorem q11EdgeS003G031082E0LogH2_exact : hsum (q11EdgeS003G031082E0LogY ^ 2) 2 4 = q11EdgeS003G031082E0LogH2 := by
  have hBridge1 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt2 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge6 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge8 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogH2 = N3.frac (22770106187959008206757785934016124233733478204897096294127071252492064) (111139804187119279742309995474525850727827365773325491634624622573421875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E0LogH3 = N3.frac (527757709937101502264230491064265281088195102887) (3598669970870171794883953054423833557055611748125) := rfl
  have hInt19 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3598669970870171794883953054423833557055611748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7190832805073294692329 : Int) * (527757709937101502264230491064265281088195102887 : Int) * (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) = (542145350535152258295786839110954088168005050231997967202146737807689 : Int) * 216185044921392674869225 * 3598669970870171794883953054423833557055611748125 := rfl
  have hBridge23 : ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH3) = N3.frac (542145350535152258295786839110954088168005050231997967202146737807689) (111139804187119279742309995474525850727827365773325491634624622573421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 111139804187119279742309995474525850727827365773325491634624622573421875 + (542145350535152258295786839110954088168005050231997967202146737807689 : Int) * 5) * (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) = (22770106187959008206757785934016124233733478204897096294127071252492064 : Int) * 5 * 111139804187119279742309995474525850727827365773325491634624622573421875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH3)) = N3.frac (22770106187959008206757785934016124233733478204897096294127071252492064) (111139804187119279742309995474525850727827365773325491634624622573421875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22770106187959008206757785934016124233733478204897096294127071252492064 : Int) * 111139804187119279742309995474525850727827365773325491634624622573421875 = (22770106187959008206757785934016124233733478204897096294127071252492064 : Int) * 111139804187119279742309995474525850727827365773325491634624622573421875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH3)) = q11EdgeS003G031082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 2 3 q11EdgeS003G031082E0LogH3 q11EdgeS003G031082E0LogH2 q11EdgeS003G031082E0LogH3_exact hBridge32
theorem q11EdgeS003G031082E0LogH1_exact : hsum (q11EdgeS003G031082E0LogY ^ 2) 1 5 = q11EdgeS003G031082E0LogH1 := by
  have hBridge1 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt2 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge6 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge8 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogH1 = N3.frac (24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043) (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E0LogH2 = N3.frac (22770106187959008206757785934016124233733478204897096294127071252492064) (111139804187119279742309995474525850727827365773325491634624622573421875) := rfl
  have hInt19 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111139804187119279742309995474525850727827365773325491634624622573421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24026763560747167188751320846569965519943469394692900794509150578428863722710030292726379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7190832805073294692329 : Int) * (22770106187959008206757785934016124233733478204897096294127071252492064 : Int) * (24026763560747167188751320846569965519943469394692900794509150578428863722710030292726379296875 : Int) = (163736026551378060135763224334469009477545138423563087849067832694975901590440786505394177056 : Int) * 216185044921392674869225 * 111139804187119279742309995474525850727827365773325491634624622573421875 := rfl
  have hBridge23 : ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH2) = N3.frac (163736026551378060135763224334469009477545138423563087849067832694975901590440786505394177056) (24026763560747167188751320846569965519943469394692900794509150578428863722710030292726379296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24026763560747167188751320846569965519943469394692900794509150578428863722710030292726379296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 24026763560747167188751320846569965519943469394692900794509150578428863722710030292726379296875 + (163736026551378060135763224334469009477545138423563087849067832694975901590440786505394177056 : Int) * 3) * (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 : Int) = (24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043 : Int) * 3 * 24026763560747167188751320846569965519943469394692900794509150578428863722710030292726379296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH2)) = N3.frac (24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043) (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043 : Int) * 72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 = (24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043 : Int) * 72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH2)) = q11EdgeS003G031082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 1 4 q11EdgeS003G031082E0LogH2 q11EdgeS003G031082E0LogH1 q11EdgeS003G031082E0LogH2_exact hBridge32
theorem q11EdgeS003G031082E0LogH0_exact : hsum (q11EdgeS003G031082E0LogY ^ 2) 0 6 = q11EdgeS003G031082E0LogH0 := by
  have hBridge1 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt2 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge6 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge8 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082E0LogH0 = N3.frac (5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924) (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082E0LogH1 = N3.frac (24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043) (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625) := rfl
  have hInt19 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7190832805073294692329 : Int) * (24517971640401301369158610519573372548376104809963590058056354076513791427481352652242561828043 : Int) * (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) = (58768211595218126145983837527436662910994205706292865171888407926362791717147417481707364622787746683893390496394049 : Int) * 216185044921392674869225 * 72080290682241501566253962539709896559830408184078702383527451735286591168130090878179137890625 := rfl
  have hBridge23 : ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH1) = N3.frac (58768211595218126145983837527436662910994205706292865171888407926362791717147417481707364622787746683893390496394049) (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 + (58768211595218126145983837527436662910994205706292865171888407926362791717147417481707364622787746683893390496394049 : Int) * 1) * (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) = (5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924 : Int) * 1 * 5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH1)) = N3.frac (5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924) (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924 : Int) * 5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 = (5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924 : Int) * 5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082E0LogY ^ 2) * q11EdgeS003G031082E0LogH1)) = q11EdgeS003G031082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 0 5 q11EdgeS003G031082E0LogH1 q11EdgeS003G031082E0LogH0 q11EdgeS003G031082E0LogH1_exact hBridge32
theorem q11EdgeS003G031082E0LogP0_exact : (q11EdgeS003G031082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082E0LogP0 := by
  have hBridge1 : q11EdgeS003G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082E0LogP1_exact : (q11EdgeS003G031082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082E0LogP1 := by
  have hBridge1 : q11EdgeS003G031082E0LogP1 = N3.frac (7190832805073294692329) (216185044921392674869225) := rfl
  have hBridge2 : q11EdgeS003G031082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt4 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge8 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge10 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7190832805073294692329 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 1 * 216185044921392674869225 := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogP0 * (q11EdgeS003G031082E0LogY ^ 2)) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7190832805073294692329 : Int) * 216185044921392674869225 = (7190832805073294692329 : Int) * 216185044921392674869225 := rfl
  have hBridge19 : (q11EdgeS003G031082E0LogP0 * (q11EdgeS003G031082E0LogY ^ 2)) = q11EdgeS003G031082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 0 q11EdgeS003G031082E0LogP0 q11EdgeS003G031082E0LogP1 q11EdgeS003G031082E0LogP0_exact hBridge19
theorem q11EdgeS003G031082E0LogP2_exact : (q11EdgeS003G031082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082E0LogP2 := by
  have hBridge1 : q11EdgeS003G031082E0LogP2 = N3.frac (51708076430518267781068882217613602771444241) (46735973647664568764726663044465370870852100625) := rfl
  have hBridge2 : q11EdgeS003G031082E0LogP1 = N3.frac (7190832805073294692329) (216185044921392674869225) := rfl
  have hBridge3 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt4 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge8 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge10 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge9.trans hBridge8
  have hInt11 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46735973647664568764726663044465370870852100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7190832805073294692329 : Int) * (7190832805073294692329 : Int) * (46735973647664568764726663044465370870852100625 : Int) = (51708076430518267781068882217613602771444241 : Int) * 216185044921392674869225 * 216185044921392674869225 := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogP1 * (q11EdgeS003G031082E0LogY ^ 2)) = N3.frac (51708076430518267781068882217613602771444241) (46735973647664568764726663044465370870852100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46735973647664568764726663044465370870852100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46735973647664568764726663044465370870852100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51708076430518267781068882217613602771444241 : Int) * 46735973647664568764726663044465370870852100625 = (51708076430518267781068882217613602771444241 : Int) * 46735973647664568764726663044465370870852100625 := rfl
  have hBridge19 : (q11EdgeS003G031082E0LogP1 * (q11EdgeS003G031082E0LogY ^ 2)) = q11EdgeS003G031082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 1 q11EdgeS003G031082E0LogP1 q11EdgeS003G031082E0LogP2 q11EdgeS003G031082E0LogP1_exact hBridge19
theorem q11EdgeS003G031082E0LogP3_exact : (q11EdgeS003G031082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082E0LogP3 := by
  have hBridge1 : q11EdgeS003G031082E0LogP3 = N3.frac (371824132283807990664783929198124520876036093650864232351073927289) (10103618562465389067482726861320531884347942343029590148602238415765625) := rfl
  have hBridge2 : q11EdgeS003G031082E0LogP2 = N3.frac (51708076430518267781068882217613602771444241) (46735973647664568764726663044465370870852100625) := rfl
  have hBridge3 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt4 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge8 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge10 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge9.trans hBridge8
  have hInt11 : (46735973647664568764726663044465370870852100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10103618562465389067482726861320531884347942343029590148602238415765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51708076430518267781068882217613602771444241 : Int) * (7190832805073294692329 : Int) * (10103618562465389067482726861320531884347942343029590148602238415765625 : Int) = (371824132283807990664783929198124520876036093650864232351073927289 : Int) * 46735973647664568764726663044465370870852100625 * 216185044921392674869225 := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogP2 * (q11EdgeS003G031082E0LogY ^ 2)) = N3.frac (371824132283807990664783929198124520876036093650864232351073927289) (10103618562465389067482726861320531884347942343029590148602238415765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10103618562465389067482726861320531884347942343029590148602238415765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10103618562465389067482726861320531884347942343029590148602238415765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (371824132283807990664783929198124520876036093650864232351073927289 : Int) * 10103618562465389067482726861320531884347942343029590148602238415765625 = (371824132283807990664783929198124520876036093650864232351073927289 : Int) * 10103618562465389067482726861320531884347942343029590148602238415765625 := rfl
  have hBridge19 : (q11EdgeS003G031082E0LogP2 * (q11EdgeS003G031082E0LogY ^ 2)) = q11EdgeS003G031082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 2 q11EdgeS003G031082E0LogP2 q11EdgeS003G031082E0LogP3 q11EdgeS003G031082E0LogP2_exact hBridge19
theorem q11EdgeS003G031082E0LogP4_exact : (q11EdgeS003G031082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082E0LogP4 := by
  have hBridge1 : q11EdgeS003G031082E0LogP4 = N3.frac (2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081) (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625) := rfl
  have hBridge2 : q11EdgeS003G031082E0LogP3 = N3.frac (371824132283807990664783929198124520876036093650864232351073927289) (10103618562465389067482726861320531884347942343029590148602238415765625) := rfl
  have hBridge3 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt4 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge8 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge10 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge9.trans hBridge8
  have hInt11 : (10103618562465389067482726861320531884347942343029590148602238415765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (371824132283807990664783929198124520876036093650864232351073927289 : Int) * (7190832805073294692329 : Int) * (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 : Int) = (2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081 : Int) * 10103618562465389067482726861320531884347942343029590148602238415765625 * 216185044921392674869225 := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogP3 * (q11EdgeS003G031082E0LogY ^ 2)) = N3.frac (2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081) (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081 : Int) * 2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 = (2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081 : Int) * 2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 := rfl
  have hBridge19 : (q11EdgeS003G031082E0LogP3 * (q11EdgeS003G031082E0LogY ^ 2)) = q11EdgeS003G031082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 3 q11EdgeS003G031082E0LogP3 q11EdgeS003G031082E0LogP4 q11EdgeS003G031082E0LogP3_exact hBridge19
theorem q11EdgeS003G031082E0LogP5_exact : (q11EdgeS003G031082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082E0LogP5 := by
  have hBridge1 : q11EdgeS003G031082E0LogP5 = N3.frac (19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649) (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625) := rfl
  have hBridge2 : q11EdgeS003G031082E0LogP4 = N3.frac (2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081) (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625) := rfl
  have hBridge3 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt4 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge8 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge10 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge9.trans hBridge8
  have hInt11 : (2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2673725168144318804969701139098958191456147937030126341624483797585048647458380972066081 : Int) * (7190832805073294692329 : Int) * (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 : Int) = (19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649 : Int) * 2184251232795197017159210986051815047267588126790263708591740961675351247519093662975125390625 * 216185044921392674869225 := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogP4 * (q11EdgeS003G031082E0LogY ^ 2)) = N3.frac (19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649) (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649 : Int) * 472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 = (19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649 : Int) * 472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 := rfl
  have hBridge19 : (q11EdgeS003G031082E0LogP4 * (q11EdgeS003G031082E0LogY ^ 2)) = q11EdgeS003G031082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 4 q11EdgeS003G031082E0LogP4 q11EdgeS003G031082E0LogP5 q11EdgeS003G031082E0LogP4_exact hBridge19
theorem q11EdgeS003G031082E0LogP6_exact : (q11EdgeS003G031082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082E0LogP6 := by
  have hBridge1 : q11EdgeS003G031082E0LogP6 = N3.frac (138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521) (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625) := rfl
  have hBridge2 : q11EdgeS003G031082E0LogP5 = N3.frac (19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649) (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625) := rfl
  have hBridge3 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hInt4 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge8 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge10 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge9.trans hBridge8
  have hInt11 : (472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19226310650842278500725965620758199905603678277456519410188106259078912477662047419946523503767256350351792649 : Int) * (7190832805073294692329 : Int) * (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 : Int) = (138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521 : Int) * 472202450881436996114801633848449443682079357270239090748610102970156074254409597623509417787672580852816648916015625 * 216185044921392674869225 := rfl
  have hBridge15 : (q11EdgeS003G031082E0LogP5 * (q11EdgeS003G031082E0LogY ^ 2)) = N3.frac (138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521) (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521 : Int) * 102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 = (138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521 : Int) * 102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 := rfl
  have hBridge19 : (q11EdgeS003G031082E0LogP5 * (q11EdgeS003G031082E0LogY ^ 2)) = q11EdgeS003G031082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0LogY ^ 2) 5 q11EdgeS003G031082E0LogP5 q11EdgeS003G031082E0LogP6 q11EdgeS003G031082E0LogP5_exact hBridge19
def q11EdgeS003G031082E0LogPositive : QI := ⟨((1880775078107 : Rat) / 1099511627776), ((1880775079233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082E0LogPositive_exact : logPos q11EdgeS003G031082E0LogArgument q11EdgeS003G031082E0LogK = q11EdgeS003G031082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082E0LogArgument q11EdgeS003G031082E0LogK q11EdgeS003G031082E0LogDown q11EdgeS003G031082E0LogUp q11EdgeS003G031082E0LogY q11EdgeS003G031082E0LogH0 q11EdgeS003G031082E0LogP6 q11EdgeS003G031082E0LogPositive
    q11EdgeS003G031082E0LogDown_exact q11EdgeS003G031082E0LogUp_exact q11EdgeS003G031082E0LogY_exact q11EdgeS003G031082E0LogH0_exact q11EdgeS003G031082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E0LogDown = N3.frac (190079128621) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G031082E0LogUp = N3.frac (760316514485) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082E0LogY = N3.frac (-84798778323) (464957035565) := rfl
  have hBridge7 : q11EdgeS003G031082E0LogH0 = N3.frac (5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924) (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875) := rfl
  have hBridge8 : q11EdgeS003G031082E0LogP6 = N3.frac (138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521) (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (190079128621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190079128620 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (464957035565 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464957035564 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-84798778323 : Int) * 1 < (0 : Int) * 464957035565 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84798778322 rfl
  have hBridge16 : q11EdgeS003G031082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082E0LogY) = N3.frac (84798778323) (464957035565) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-84798778323) (464957035565))
  have hInt18 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-84798778323 : Int) * (5252995171291025083408801809860380543413867135678922863406599540598079608515652991340310960287186136064876528572565924 : Int) * (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 : Int) = (-445447573062097049767415569861391605281374796882611943997432643058410191562025481088258867775280353569604380292790793408579665452 : Int) * 464957035565 * 5194226959695806957262817972332943880502872929972629998234711132671716816798505573858603595664398389380983138076171875 := rfl
  have hBridge22 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0) = N3.frac (-445447573062097049767415569861391605281374796882611943997432643058410191562025481088258867775280353569604380292790793408579665452) (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-445447573062097049767415569861391605281374796882611943997432643058410191562025481088258867775280353569604380292790793408579665452 : Int) * (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 : Int) = (-890895146124194099534831139722783210562749593765223887994865286116820383124050962176517735550560707139208760585581586817159330904 : Int) * 1 * 2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) = N3.frac (-890895146124194099534831139722783210562749593765223887994865286116820383124050962176517735550560707139208760585581586817159330904) (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47464259302884095226703852558547481653968688735121071527864979677713512852229858370275849075230466951389762509809056260681663731182971036436221923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84798778323 : Int) * (138253185348606743647741750448466293907277736843985330178256761995455426724370428343799231407478316746796031997610556518122058889521 : Int) * (47464259302884095226703852558547481653968688735121071527864979677713512852229858370275849075230466951389762509809056260681663731182971036436221923828125 : Int) = (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283 : Int) * 464957035565 * 102083108055795175085757286444960693653266041712920330283990633816861819814604870265107608008220949763121501954789021863548889798554931640625 := rfl
  have hBridge32 : ((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) = N3.frac (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283) (47464259302884095226703852558547481653968688735121071527864979677713512852229858370275849075230466951389762509809056260681663731182971036436221923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (464957035565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-84798778323 : Int) * (-84798778323 : Int) * (216185044921392674869225 : Int) = (7190832805073294692329 : Int) * 464957035565 * 464957035565 := rfl
  have hBridge37 : (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) = N3.frac (7190832805073294692329) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082E0LogY ^ 2) = (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogY) := pow_two q11EdgeS003G031082E0LogY
  have hBridge39 : (q11EdgeS003G031082E0LogY ^ 2) = N3.frac (7190832805073294692329) (216185044921392674869225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 216185044921392674869225 - (7190832805073294692329 : Int) * 1) * (216185044921392674869225 : Int) = (208994212116319380176896 : Int) * 1 * 216185044921392674869225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2)) = N3.frac (208994212116319380176896) (216185044921392674869225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (47464259302884095226703852558547481653968688735121071527864979677713512852229858370275849075230466951389762509809056260681663731182971036436221923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (216185044921392674869225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (45885484263251786043615430068253083285867689926922554574016276403892160431858973581488486327525139757911679309803723137410011310090147489382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (208994212116319380176896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283 : Int) * 216185044921392674869225 * (45885484263251786043615430068253083285867689926922554574016276403892160431858973581488486327525139757911679309803723137410011310090147489382400000000000 : Int) = (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283 : Int) * 47464259302884095226703852558547481653968688735121071527864979677713512852229858370275849075230466951389762509809056260681663731182971036436221923828125 * (208994212116319380176896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))) = N3.frac (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283) (45885484263251786043615430068253083285867689926922554574016276403892160431858973581488486327525139757911679309803723137410011310090147489382400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (45885484263251786043615430068253083285867689926922554574016276403892160431858973581488486327525139757911679309803723137410011310090147489382400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283 : Int) * (22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 : Int) = (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283 : Int) * 1 * 45885484263251786043615430068253083285867689926922554574016276403892160431858973581488486327525139757911679309803723137410011310090147489382400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2)))) = N3.frac (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283) (22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G031082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G031082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G031082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((760316514485 : Int) * 274877906944 - (190079128621 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G031082E0LogUp - q11EdgeS003G031082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (760316514484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (190079128621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (760316514484 : Int) = (1 : Int) * 1099511627776 * (190079128621 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082E0LogUp - q11EdgeS003G031082E0LogDown) / q11EdgeS003G031082E0LogDown) = N3.frac (1) (760316514484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (50474032689576964647976973075078391614454458919614810031417904044281376475044870939637334960277653733702847240784095451151012441099162238320640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-890895146124194099534831139722783210562749593765223887994865286116820383124050962176517735550560707139208760585581586817159330904 : Int) * 22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 - (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283 : Int) * 2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375) * (50474032689576964647976973075078391614454458919614810031417904044281376475044870939637334960277653733702847240784095451151012441099162238320640000000000 : Int) = (-18619192940040059793725601311849056565524547215412644923937130716188369324254468229019593399427444893643589813412278110349319632429160925021087870596621 : Int) * 2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 * 22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) = N3.frac (-18619192940040059793725601311849056565524547215412644923937130716188369324254468229019593399427444893643589813412278110349319632429160925021087870596621) (50474032689576964647976973075078391614454458919614810031417904044281376475044870939637334960277653733702847240784095451151012441099162238320640000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (50474032689576964647976973075078391614454458919614810031417904044281376475044870939637334960277653733702847240784095451151012441099162238320640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-18619192940040059793725601311849056565524547215412644923937130716188369324254468229019593399427444893643589813412278110349319632429160925021087870596621 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 50474032689576964647976973075078391614454458919614810031417904044281376475044870939637334960277653733702847240784095451151012441099162238320640000000000) * (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 : Int) = (4215752314979116165920704687786713853945667138306499627089797610044836214856389786425298269708512469543361104872833520518717848530805073384496652643397371961543 : Int) * 50474032689576964647976973075078391614454458919614810031417904044281376475044870939637334960277653733702847240784095451151012441099162238320640000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) + ((q11EdgeS003G031082E0LogK : Rat) * L2.lo)) = N3.frac (4215752314979116165920704687786713853945667138306499627089797610044836214856389786425298269708512469543361104872833520518717848530805073384496652643397371961543) (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-890895146124194099534831139722783210562749593765223887994865286116820383124050962176517735550560707139208760585581586817159330904 : Int) * 22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 + (11723701216825134731487741095831479092380610323026241649649957235028395864227257974862387055740533066240735237861392447864895204028842826653283 : Int) * 2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375) * (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 : Int) = (-93095964442278872198475042466514978719330196044689797513108337288642787450647632132098291550164709241926221609765215318795964309118110136470897166610879 : Int) * 2415092369231965137009422491014129773868123398985959880565802471331144869457791345543425486310568561735742495265147952163427734375 * 22942742131625893021807715034126541642933844963461277287008138201946080215929486790744243163762569878955839654901861568705005655045073744691200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) = N3.frac (-93095964442278872198475042466514978719330196044689797513108337288642787450647632132098291550164709241926221609765215318795964309118110136470897166610879) (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (760316514484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-93095964442278872198475042466514978719330196044689797513108337288642787450647632132098291550164709241926221609765215318795964309118110136470897166610879 : Int) * 760316514484 + (1 : Int) * 252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000) * (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 : Int) = (-93095964441946944430709588165674414596362114724604566619811151456636445447756008298480390651556682111957684404266950646429844459417524710346097166610879 : Int) * 252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 * 760316514484 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) + ((q11EdgeS003G031082E0LogUp - q11EdgeS003G031082E0LogDown) / q11EdgeS003G031082E0LogDown)) = N3.frac (-93095964441946944430709588165674414596362114724604566619811151456636445447756008298480390651556682111957684404266950646429844459417524710346097166610879) (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-93095964441946944430709588165674414596362114724604566619811151456636445447756008298480390651556682111957684404266950646429844459417524710346097166610879 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000) * (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 : Int) = (4215752317501121581337457899543691614697427645616898395391470647233309098879706206418284568465409104507763689708757394652724649422797664659170552770240276586297 : Int) * 252370163447884823239884865375391958072272294598074050157089520221406882375224354698186674801388268668514236203920477255755062205495811191603200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) + ((q11EdgeS003G031082E0LogUp - q11EdgeS003G031082E0LogDown) / q11EdgeS003G031082E0LogDown)) + ((q11EdgeS003G031082E0LogK : Rat) * L2.hi)) = N3.frac (4215752317501121581337457899543691614697427645616898395391470647233309098879706206418284568465409104507763689708757394652724649422797664659170552770240276586297) (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1880775078107 : Int) * 2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 ≤ (4215752314979116165920704687786713853945667138306499627089797610044836214856389786425298269708512469543361104872833520518717848530805073384496652643397371961543 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 824231739083131723328559430410541364299216326284515960295429816138340675241043139776434475566510894711603940376492135644041838731098631389097704236686002618368 rfl
  have hInt115 : (4215752314979116165920704687786713853945667138306499627089797610044836214856389786425298269708512469543361104872833520518717848530805073384496652643397371961543 : Int) * 1099511627776 < ((1880775078107 : Int)+1) * 2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1640320638337618503623441208021020726250317800649800935769897529773835910454507199073044770540796416504355397552418775056691190619446399778902295763313997381631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) + ((q11EdgeS003G031082E0LogK : Rat) * L2.lo))) = N3.frac (1880775078107) 1099511627776 := root129_rdn_cert (1880775078107 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1880775079233 : Int)-1) * 2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 < (4215752317501121581337457899543691614697427645616898395391470647233309098879706206418284568465409104507763689708757394652724649422797664659170552770240276586297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1177086705500535682118479845302870346641420952216000030029768881053582652144147783573147020732947645085941500253677603128486615916893219436592640035875006185471 rfl
  have hInt119 : (4215752317501121581337457899543691614697427645616898395391470647233309098879706206418284568465409104507763689708757394652724649422797664659170552770240276586297 : Int) * 1099511627776 ≤ (1880775079233 : Int) * 2464552377420750226952000638431562090549534126934316896065327345912176585695550338849479246107307311215959337928910910700733029350545031168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1287465671920214544833520793128691743908113174718316866035558464858593933551402555276332225374359666130017837675233307572246413433651811731407359964124993814528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) + ((q11EdgeS003G031082E0LogUp - q11EdgeS003G031082E0LogDown) / q11EdgeS003G031082E0LogDown)) + ((q11EdgeS003G031082E0LogK : Rat) * L2.hi))) = N3.frac (1880775079233) 1099511627776 := root129_rup_cert (1880775079233 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082E0LogPositive.lo = N3.frac (1880775078107) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G031082E0LogPositive.hi = N3.frac (1880775079233) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1880775078107 : Int) * 1099511627776 = (1880775078107 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) + ((q11EdgeS003G031082E0LogK : Rat) * L2.lo))) = q11EdgeS003G031082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1880775079233 : Int) * 1099511627776 = (1880775079233 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082E0LogY * q11EdgeS003G031082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082E0LogY) * q11EdgeS003G031082E0LogP6) / ((1 : Rat) - (q11EdgeS003G031082E0LogY ^ 2))))) + ((q11EdgeS003G031082E0LogUp - q11EdgeS003G031082E0LogDown) / q11EdgeS003G031082E0LogDown)) + ((q11EdgeS003G031082E0LogK : Rat) * L2.hi))) = q11EdgeS003G031082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082E0LogValue : QI := ⟨((1880775078107 : Rat) / 1099511627776), ((1880775079233 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082E0LogValue_exact : logI q11EdgeS003G031082E0LogArgument = q11EdgeS003G031082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082E0LogArgument q11EdgeS003G031082E0LogK q11EdgeS003G031082E0LogPositive q11EdgeS003G031082E0LogValue q11EdgeS003G031082E0LogK_exact q11EdgeS003G031082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E0LogArgument = N3.frac (9318740671575744966683892331670485895953841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (9318740671575744966683892331670485895953841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9318740671575744966683892331670485895953840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082E0LogPositive.lo = N3.frac (1880775078107) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082E0LogPositive.hi = N3.frac (1880775079233) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082E0LogValue.lo = N3.frac (1880775078107) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082E0LogValue.hi = N3.frac (1880775079233) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1880775078107 : Int) * 1099511627776 = (1880775078107 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082E0LogPositive.lo = q11EdgeS003G031082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1880775079233 : Int) * 1099511627776 = (1880775079233 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082E0LogPositive.hi = q11EdgeS003G031082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082E0AtanMagnitude : Rat := ((3000807624632163777721 : Rat) / 560262680825000000000)
def q11EdgeS003G031082E0AtanReduced : Rat := ((560262680825000000000 : Rat) / 3000807624632163777721)
def q11EdgeS003G031082E0AtanRatio : Rat := ((-759756901332163777721 : Rat) / 12563493179353655110884)
def q11EdgeS003G031082E0AtanDown : Rat := ((-33245592423 : Rat) / 549755813888)
def q11EdgeS003G031082E0AtanUp : Rat := ((-66491184845 : Rat) / 1099511627776)
def q11EdgeS003G031082E0AtanIndex : Nat := 1
theorem q11EdgeS003G031082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082E0AtanArgument = q11EdgeS003G031082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082E0AtanArgument = N3.frac (3000807624632163777721) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (3000807624632163777721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000807624632163777721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082E0AtanMagnitude = N3.frac (3000807624632163777721) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3000807624632163777721 : Int) * 560262680825000000000 = (3000807624632163777721 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082E0AtanArgument = q11EdgeS003G031082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082E0AtanMagnitude = q11EdgeS003G031082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G031082E0AtanMagnitude = N3.frac (3000807624632163777721) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (3000807624632163777721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2440544943807163777720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (3000807624632163777721 : Int) = (560262680825000000000 : Int) * 1 * (3000807624632163777721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082E0AtanMagnitude) = N3.frac (560262680825000000000) (3000807624632163777721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082E0AtanReduced = N3.frac (560262680825000000000) (3000807624632163777721) := rfl
  have hInt14 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 3000807624632163777721 = (560262680825000000000 : Int) * 3000807624632163777721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082E0AtanMagnitude) = q11EdgeS003G031082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082E0AtanIndex_exact : atIdx q11EdgeS003G031082E0AtanReduced = q11EdgeS003G031082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G031082E0AtanReduced = N3.frac (560262680825000000000) (3000807624632163777721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3000807624632163777721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000807624632163777720 rfl
  have hInt12 : (1 : Int) * 3000807624632163777721 ≤ (560262680825000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1481293821967836222279 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3000807624632163777721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3000807624632163777720 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (560262680825000000000 : Int) * 8 < (3 : Int) * 3000807624632163777721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4520321427296491333162 rfl
  have hBridge25 : q11EdgeS003G031082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082E0AtanIndex]
theorem q11EdgeS003G031082E0AtanRatio_exact : (q11EdgeS003G031082E0AtanReduced - (q11EdgeS003G031082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082E0AtanReduced * ((q11EdgeS003G031082E0AtanIndex : Rat) / 4)) = q11EdgeS003G031082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G031082E0AtanReduced = N3.frac (560262680825000000000) (3000807624632163777721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12003230498528655110884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 4 - (1 : Int) * 3000807624632163777721) * (12003230498528655110884 : Int) = (-759756901332163777721 : Int) * 3000807624632163777721 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082E0AtanReduced - ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-759756901332163777721) (12003230498528655110884) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (1 : Int) * (3000807624632163777721 : Int) = (140065670206250000000 : Int) * 3000807624632163777721 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082E0AtanReduced * ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (140065670206250000000) (3000807624632163777721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3000807624632163777721 + (140065670206250000000 : Int) * 1) * (3000807624632163777721 : Int) = (3140873294838413777721 : Int) * 1 * 3000807624632163777721 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082E0AtanReduced * ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3140873294838413777721) (3000807624632163777721) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12003230498528655110884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3000807624632163777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12563493179353655110884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3140873294838413777721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-759756901332163777721 : Int) * 3000807624632163777721 * (12563493179353655110884 : Int) = (-759756901332163777721 : Int) * 12003230498528655110884 * (3140873294838413777721 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082E0AtanReduced - ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082E0AtanReduced * ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-759756901332163777721) (12563493179353655110884) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082E0AtanRatio = N3.frac (-759756901332163777721) (12563493179353655110884) := rfl
  have hInt35 : (12563493179353655110884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12563493179353655110884 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-759756901332163777721 : Int) * 12563493179353655110884 = (-759756901332163777721 : Int) * 12563493179353655110884 := rfl
  have hBridge38 : ((q11EdgeS003G031082E0AtanReduced - ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082E0AtanReduced * ((q11EdgeS003G031082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082E0AtanDown_exact : rdn q11EdgeS003G031082E0AtanRatio = q11EdgeS003G031082E0AtanDown := by
  have hBridge1 : q11EdgeS003G031082E0AtanRatio = N3.frac (-759756901332163777721) (12563493179353655110884) := rfl
  have hInt2 : 0 < (12563493179353655110884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-66491184846 : Int) * 12563493179353655110884 ≤ (-759756901332163777721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2086894677278516885368 rfl
  have hInt4 : (-759756901332163777721 : Int) * 1099511627776 < ((-66491184846 : Int)+1) * 12563493179353655110884 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10476598502075138225515 rfl
  have hBridge5 : (rdn q11EdgeS003G031082E0AtanRatio) = N3.frac (-66491184846) 1099511627776 := root129_rdn_cert (-66491184846 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66491184846 : Int) * 549755813888 = (-33245592423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082E0AtanRatio) = q11EdgeS003G031082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082E0AtanUp_exact : rup q11EdgeS003G031082E0AtanRatio = q11EdgeS003G031082E0AtanUp := by
  have hBridge1 : q11EdgeS003G031082E0AtanRatio = N3.frac (-759756901332163777721) (12563493179353655110884) := rfl
  have hInt2 : 0 < (12563493179353655110884 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-66491184845 : Int)-1) * 12563493179353655110884 < (-759756901332163777721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2086894677278516885367 rfl
  have hInt4 : (-759756901332163777721 : Int) * 1099511627776 ≤ (-66491184845 : Int) * 12563493179353655110884 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10476598502075138225516 rfl
  have hBridge5 : (rup q11EdgeS003G031082E0AtanRatio) = N3.frac (-66491184845) 1099511627776 := root129_rup_cert (-66491184845 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082E0AtanUp = N3.frac (-66491184845) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-66491184845 : Int) * 1099511627776 = (-66491184845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082E0AtanRatio) = q11EdgeS003G031082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082E0AtanH0 : Rat := ((969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373 : Rat) / (385 * 2 ^ 390))
def q11EdgeS003G031082E0AtanH1 : Rat := ((3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS003G031082E0AtanH2 : Rat := ((2120200845482916746305157745170610750935723754287797019134560946589363693 : Rat) / (385 * 2 ^ 234))
def q11EdgeS003G031082E0AtanH3 : Rat := ((1001932967771545410646218882186836166961012713255 : Rat) / (77 * 2 ^ 156))
def q11EdgeS003G031082E0AtanH4 : Rat := ((3314598579200224115343623 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G031082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082E0AtanP1 : Rat := ((1105269415556235010929 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G031082E0AtanP2 : Rat := ((1221620480964021315573426260453184749443041 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G031082E0AtanP3 : Rat := ((1350219755026630557091483865360502856788984321490321037297995089 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G031082E0AtanP4 : Rat := ((1492356599510766765451418023958768642930615950528735476967526584441071849959703327681 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G031082E0AtanP5 : Rat := ((1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G031082E0AtanP6 : Rat := ((1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G031082E0AtanH6_exact : hsum (-q11EdgeS003G031082E0AtanDown ^ 2) 6 0 = q11EdgeS003G031082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge8 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (-1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082E0AtanH5_exact : hsum (-q11EdgeS003G031082E0AtanDown ^ 2) 5 1 = q11EdgeS003G031082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge8 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (-1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1105269415556235010929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH6)) = q11EdgeS003G031082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E0AtanDown ^ 2) 5 0 q11EdgeS003G031082E0AtanH6 q11EdgeS003G031082E0AtanH5 q11EdgeS003G031082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_1d962a15d28c63c8 : q11EdgeS003G031082E0AtanH4 = N3.frac (3314598579200224115343623) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanH4_exact : hsum (-q11EdgeS003G031082E0AtanDown ^ 2) 4 2 = q11EdgeS003G031082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge8 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (-1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E0AtanH4 = N3.frac (3314598579200224115343623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d962a15d28c63c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1105269415556235010929 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1105269415556235010929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH5) = N3.frac (-1105269415556235010929) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1105269415556235010929 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3314598579200224115343623 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH5)) = N3.frac (3314598579200224115343623) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3314598579200224115343623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3314598579200224115343623 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH5)) = q11EdgeS003G031082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E0AtanDown ^ 2) 4 1 q11EdgeS003G031082E0AtanH5 q11EdgeS003G031082E0AtanH4 q11EdgeS003G031082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e2dab5ccc7cc7e5a : q11EdgeS003G031082E0AtanH3 = N3.frac (1001932967771545410646218882186836166961012713255) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanH3_exact : hsum (-q11EdgeS003G031082E0AtanDown ^ 2) 3 3 = q11EdgeS003G031082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge8 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (-1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E0AtanH3 = N3.frac (1001932967771545410646218882186836166961012713255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e2dab5ccc7cc7e5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E0AtanH4 = N3.frac (3314598579200224115343623) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1d962a15d28c63c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1105269415556235010929 : Int) * (3314598579200224115343623 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-407058270492906516973491472229772721777272863 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH4) = N3.frac (-407058270492906516973491472229772721777272863) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-407058270492906516973491472229772721777272863 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1001932967771545410646218882186836166961012713255 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH4)) = N3.frac (1001932967771545410646218882186836166961012713255) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1001932967771545410646218882186836166961012713255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1001932967771545410646218882186836166961012713255 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH4)) = q11EdgeS003G031082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E0AtanDown ^ 2) 3 2 q11EdgeS003G031082E0AtanH4 q11EdgeS003G031082E0AtanH3 q11EdgeS003G031082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0cbb847185263f5c : q11EdgeS003G031082E0AtanH2 = N3.frac (2120200845482916746305157745170610750935723754287797019134560946589363693) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanH2_exact : hsum (-q11EdgeS003G031082E0AtanDown ^ 2) 2 4 = q11EdgeS003G031082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge8 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (-1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E0AtanH2 = N3.frac (2120200845482916746305157745170610750935723754287797019134560946589363693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0cbb847185263f5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E0AtanH3 = N3.frac (1001932967771545410646218882186836166961012713255) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e2dab5ccc7cc7e5a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1105269415556235010929 : Int) * (1001932967771545410646218882186836166961012713255 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1107405865715380044949412082142617683843561828136407971099302868163895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH3) = N3.frac (-1107405865715380044949412082142617683843561828136407971099302868163895) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1107405865715380044949412082142617683843561828136407971099302868163895 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2120200845482916746305157745170610750935723754287797019134560946589363693 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH3)) = N3.frac (2120200845482916746305157745170610750935723754287797019134560946589363693) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2120200845482916746305157745170610750935723754287797019134560946589363693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2120200845482916746305157745170610750935723754287797019134560946589363693 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH3)) = q11EdgeS003G031082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E0AtanDown ^ 2) 2 3 q11EdgeS003G031082E0AtanH3 q11EdgeS003G031082E0AtanH2 q11EdgeS003G031082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_02c577fdeb9eeeb7 : q11EdgeS003G031082E0AtanH1 = N3.frac (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanH1_exact : hsum (-q11EdgeS003G031082E0AtanDown ^ 2) 1 5 = q11EdgeS003G031082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge8 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (-1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E0AtanH1 = N3.frac (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02c577fdeb9eeeb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E0AtanH2 = N3.frac (2120200845482916746305157745170610750935723754287797019134560946589363693) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0cbb847185263f5c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1105269415556235010929 : Int) * (2120200845482916746305157745170610750935723754287797019134560946589363693 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-2343393149348738725141270349151286558633481764519614352420397669268318384432100894051010800797 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH2) = N3.frac (-2343393149348738725141270349151286558633481764519614352420397669268318384432100894051010800797) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-2343393149348738725141270349151286558633481764519614352420397669268318384432100894051010800797 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH2)) = N3.frac (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH2)) = q11EdgeS003G031082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E0AtanDown ^ 2) 1 4 q11EdgeS003G031082E0AtanH2 q11EdgeS003G031082E0AtanH1 q11EdgeS003G031082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_73c02b3f36e5209b : q11EdgeS003G031082E0AtanH0 = N3.frac (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanH0_exact : hsum (-q11EdgeS003G031082E0AtanDown ^ 2) 0 6 = q11EdgeS003G031082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge8 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (-1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082E0AtanH0 = N3.frac (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73c02b3f36e5209b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082E0AtanH1 = N3.frac (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_02c577fdeb9eeeb7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-1105269415556235010929 : Int) * (3205294073792384962426464301746599125175823152781875986745906850006080179321495149500817293654569 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-1180904502542124314347487120454035572854480582133145174969131414663815047366970671025149335488892095645838796688594867 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH1) = N3.frac (-1180904502542124314347487120454035572854480582133145174969131414663815047366970671025149335488892095645838796688594867) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-1180904502542124314347487120454035572854480582133145174969131414663815047366970671025149335488892095645838796688594867 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH1)) = N3.frac (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082E0AtanDown ^ 2)) * q11EdgeS003G031082E0AtanH1)) = q11EdgeS003G031082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082E0AtanDown ^ 2) 0 5 q11EdgeS003G031082E0AtanH1 q11EdgeS003G031082E0AtanH0 q11EdgeS003G031082E0AtanH1_exact hBridge33
theorem q11EdgeS003G031082E0AtanP0_exact : (q11EdgeS003G031082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6b816f0d11368c1c : q11EdgeS003G031082E0AtanP1 = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanP1_exact : (q11EdgeS003G031082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G031082E0AtanP1 = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b816f0d11368c1c
  have hBridge2 : q11EdgeS003G031082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge10 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1105269415556235010929 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0AtanP0 * (q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1105269415556235010929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1105269415556235010929 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E0AtanP0 * (q11EdgeS003G031082E0AtanDown ^ 2)) = q11EdgeS003G031082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0AtanDown ^ 2) 0 q11EdgeS003G031082E0AtanP0 q11EdgeS003G031082E0AtanP1 q11EdgeS003G031082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c78cec08f8a16f89 : q11EdgeS003G031082E0AtanP2 = N3.frac (1221620480964021315573426260453184749443041) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanP2_exact : (q11EdgeS003G031082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G031082E0AtanP2 = N3.frac (1221620480964021315573426260453184749443041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c78cec08f8a16f89
  have hBridge2 : q11EdgeS003G031082E0AtanP1 = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b816f0d11368c1c
  have hBridge3 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge10 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1105269415556235010929 : Int) * (1105269415556235010929 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1221620480964021315573426260453184749443041 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0AtanP1 * (q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (1221620480964021315573426260453184749443041) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1221620480964021315573426260453184749443041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1221620480964021315573426260453184749443041 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E0AtanP1 * (q11EdgeS003G031082E0AtanDown ^ 2)) = q11EdgeS003G031082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0AtanDown ^ 2) 1 q11EdgeS003G031082E0AtanP1 q11EdgeS003G031082E0AtanP2 q11EdgeS003G031082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_008dacb859aaec04 : q11EdgeS003G031082E0AtanP3 = N3.frac (1350219755026630557091483865360502856788984321490321037297995089) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanP3_exact : (q11EdgeS003G031082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G031082E0AtanP3 = N3.frac (1350219755026630557091483865360502856788984321490321037297995089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_008dacb859aaec04
  have hBridge2 : q11EdgeS003G031082E0AtanP2 = N3.frac (1221620480964021315573426260453184749443041) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c78cec08f8a16f89
  have hBridge3 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge10 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1221620480964021315573426260453184749443041 : Int) * (1105269415556235010929 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1350219755026630557091483865360502856788984321490321037297995089 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0AtanP2 * (q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (1350219755026630557091483865360502856788984321490321037297995089) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1350219755026630557091483865360502856788984321490321037297995089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1350219755026630557091483865360502856788984321490321037297995089 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E0AtanP2 * (q11EdgeS003G031082E0AtanDown ^ 2)) = q11EdgeS003G031082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0AtanDown ^ 2) 2 q11EdgeS003G031082E0AtanP2 q11EdgeS003G031082E0AtanP3 q11EdgeS003G031082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_af3479ca4f71b095 : q11EdgeS003G031082E0AtanP4 = N3.frac (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanP4_exact : (q11EdgeS003G031082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G031082E0AtanP4 = N3.frac (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af3479ca4f71b095
  have hBridge2 : q11EdgeS003G031082E0AtanP3 = N3.frac (1350219755026630557091483865360502856788984321490321037297995089) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_008dacb859aaec04
  have hBridge3 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge10 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1350219755026630557091483865360502856788984321490321037297995089 : Int) * (1105269415556235010929 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0AtanP3 * (q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E0AtanP3 * (q11EdgeS003G031082E0AtanDown ^ 2)) = q11EdgeS003G031082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0AtanDown ^ 2) 3 q11EdgeS003G031082E0AtanP3 q11EdgeS003G031082E0AtanP4 q11EdgeS003G031082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a7f056954f949cf6 : q11EdgeS003G031082E0AtanP5 = N3.frac (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanP5_exact : (q11EdgeS003G031082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G031082E0AtanP5 = N3.frac (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a7f056954f949cf6
  have hBridge2 : q11EdgeS003G031082E0AtanP4 = N3.frac (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_af3479ca4f71b095
  have hBridge3 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge10 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1492356599510766765451418023958768642930615950528735476967526584441071849959703327681 : Int) * (1105269415556235010929 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0AtanP4 * (q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E0AtanP4 * (q11EdgeS003G031082E0AtanDown ^ 2)) = q11EdgeS003G031082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0AtanDown ^ 2) 4 q11EdgeS003G031082E0AtanP4 q11EdgeS003G031082E0AtanP5 q11EdgeS003G031082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_59b52e299802fa63 : q11EdgeS003G031082E0AtanP6 = N3.frac (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanP6_exact : (q11EdgeS003G031082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G031082E0AtanP6 = N3.frac (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_59b52e299802fa63
  have hBridge2 : q11EdgeS003G031082E0AtanP5 = N3.frac (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a7f056954f949cf6
  have hBridge3 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-33245592423 : Int) * (-33245592423 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1105269415556235010929 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082E0AtanDown ^ 2) = (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanDown) := pow_two q11EdgeS003G031082E0AtanDown
  have hBridge10 : (q11EdgeS003G031082E0AtanDown ^ 2) = N3.frac (1105269415556235010929) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1649456106542755458490767638095403686267519037176458063148696983341713763052606712378342005297238703225649 : Int) * (1105269415556235010929 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082E0AtanP5 * (q11EdgeS003G031082E0AtanDown ^ 2)) = N3.frac (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082E0AtanP5 * (q11EdgeS003G031082E0AtanDown ^ 2)) = q11EdgeS003G031082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082E0AtanDown ^ 2) 5 q11EdgeS003G031082E0AtanP5 q11EdgeS003G031082E0AtanP6 q11EdgeS003G031082E0AtanP5_exact hBridge19
def q11EdgeS003G031082E0AtanSeries : QI := ⟨((-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543 : Rat) / (5005 * 2 ^ 507)), ((-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS003G031082E0AtanShifted : QI := ⟨((36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033 : Rat) / (477313995361328125 * 2 ^ 507)), ((36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G031082E0AtanPositive : QI := ⟨((277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409 : Rat) / (477313995361328125 * 2 ^ 507)), ((277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS003G031082E0AtanValue : QI := ⟨((1524162246331 : Rat) / 1099511627776), ((1524162246333 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_199473e8d42c71a9 : q11EdgeS003G031082E0AtanSeries.lo = N3.frac (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c8f89e66136e03a : q11EdgeS003G031082E0AtanSeries.hi = N3.frac (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanSeries_exact : atser q11EdgeS003G031082E0AtanRatio = q11EdgeS003G031082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082E0AtanRatio q11EdgeS003G031082E0AtanDown q11EdgeS003G031082E0AtanUp q11EdgeS003G031082E0AtanH0 q11EdgeS003G031082E0AtanP6 q11EdgeS003G031082E0AtanSeries
    q11EdgeS003G031082E0AtanDown_exact q11EdgeS003G031082E0AtanUp_exact q11EdgeS003G031082E0AtanH0_exact q11EdgeS003G031082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E0AtanDown = N3.frac (-33245592423) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082E0AtanUp = N3.frac (-66491184845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082E0AtanH0 = N3.frac (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_73c02b3f36e5209b
  have hBridge7 : q11EdgeS003G031082E0AtanP6 = N3.frac (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_59b52e299802fa63
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-33245592423 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33245592422 rfl
  have hBridge11 : q11EdgeS003G031082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-33245592423 : Int) * (969684528176617843476208060947084608584310295042135460723276818065950769402324298794222371184875429293829474884471351373 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (-32237736602648896182839222691793918267090467101533713138761385882424922413532932946581987299640988104329809430873249559566779446779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanH0) = N3.frac (-32237736602648896182839222691793918267090467101533713138761385882424922413532932946581987299640988104329809430873249559566779446779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G031082E0AtanDown) = N3.frac (33245592423) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-33245592423) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (33245592423 : Int) * (1823093386864174233543862901118025089531340685897067394089956080847386354667790721148639737926511747528981029207575659068117921 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (60609819688752998628857680903560213145247036528091166714877398861822643212097093881168923127966344684469980677534119025314252395268112583 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G031082E0AtanDown) * q11EdgeS003G031082E0AtanP6) = N3.frac (60609819688752998628857680903560213145247036528091166714877398861822643212097093881168923127966344684469980677534119025314252395268112583) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (60609819688752998628857680903560213145247036528091166714877398861822643212097093881168923127966344684469980677534119025314252395268112583 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (60609819688752998628857680903560213145247036528091166714877398861822643212097093881168923127966344684469980677534119025314252395268112583 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G031082E0AtanDown) * q11EdgeS003G031082E0AtanP6) / (13 : Rat)) = N3.frac (60609819688752998628857680903560213145247036528091166714877398861822643212097093881168923127966344684469980677534119025314252395268112583) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-32237736602648896182839222691793918267090467101533713138761385882424922413532932946581987299640988104329809430873249559566779446779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (60609819688752998628857680903560213145247036528091166714877398861822643212097093881168923127966344684469980677534119025314252395268112583 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanH0) - (((-q11EdgeS003G031082E0AtanDown) * q11EdgeS003G031082E0AtanP6) / (13 : Rat))) = N3.frac (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-32237736602648896182839222691793918267090467101533713138761385882424922413532932946581987299640988104329809430873249559566779446779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (60609819688752998628857680903560213145247036528091166714877398861822643212097093881168923127966344684469980677534119025314252395268112583 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-126662354470852982111959095960539493173826490445272248508382319464177193177110818302609366924359458247114671302900315364601367750489010409885475084529128633 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanH0) + (((-q11EdgeS003G031082E0AtanDown) * q11EdgeS003G031082E0AtanP6) / (13 : Rat))) = N3.frac (-126662354470852982111959095960539493173826490445272248508382319464177193177110818302609366924359458247114671302900315364601367750489010409885475084529128633) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66491184845 : Int) * 549755813888 - (-33245592423 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G031082E0AtanUp - q11EdgeS003G031082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-126662354470852982111959095960539493173826490445272248508382319464177193177110818302609366924359458247114671302900315364601367750489010409885475084529128633 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanH0) + (((-q11EdgeS003G031082E0AtanDown) * q11EdgeS003G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G031082E0AtanUp - q11EdgeS003G031082E0AtanDown)) = N3.frac (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G031082E0AtanSeries.lo = N3.frac (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_199473e8d42c71a9
  have hBridge53 : q11EdgeS003G031082E0AtanSeries.hi = N3.frac (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c8f89e66136e03a
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanH0) - (((-q11EdgeS003G031082E0AtanDown) * q11EdgeS003G031082E0AtanP6) / (13 : Rat))) = q11EdgeS003G031082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G031082E0AtanDown * q11EdgeS003G031082E0AtanH0) + (((-q11EdgeS003G031082E0AtanDown) * q11EdgeS003G031082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G031082E0AtanUp - q11EdgeS003G031082E0AtanDown)) = q11EdgeS003G031082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3a33a9795e5477cb : q11EdgeS003G031082E0AtanShifted.lo = N3.frac (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32e439b901564bce : q11EdgeS003G031082E0AtanShifted.hi = N3.frac (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanShifted_exact : atanS q11EdgeS003G031082E0AtanReduced = q11EdgeS003G031082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082E0AtanReduced q11EdgeS003G031082E0AtanRatio q11EdgeS003G031082E0AtanIndex q11EdgeS003G031082E0AtanSeries q11EdgeS003G031082E0AtanShifted
    q11EdgeS003G031082E0AtanIndex_exact q11EdgeS003G031082E0AtanRatio_exact q11EdgeS003G031082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082E0AtanSeries.lo = N3.frac (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_199473e8d42c71a9
  have hBridge9 : q11EdgeS003G031082E0AtanSeries.hi = N3.frac (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c8f89e66136e03a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-126662354470853028781520256300348437394240786186636370348600446094375563632707941906044640239121746747185479836985722406486489451760659901859819440975817543 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082E0AtanSeries.lo) = N3.frac (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (-126662354468945712642436202757650712151473609908129702890213596245176939199702983152121949086383123768863599853235406454657197810597443378846066165100663993 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082E0AtanSeries.hi) = N3.frac (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082E0AtanShifted.lo = N3.frac (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a33a9795e5477cb
  have hBridge21 : q11EdgeS003G031082E0AtanShifted.hi = N3.frac (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32e439b901564bce
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082E0AtanSeries.lo) = q11EdgeS003G031082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082E0AtanSeries.hi) = q11EdgeS003G031082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fb997487300610db : q11EdgeS003G031082E0AtanPositive.lo = N3.frac (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9fe617628810aea0 : q11EdgeS003G031082E0AtanPositive.hi = N3.frac (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G031082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082E0AtanPositive_exact : atanP q11EdgeS003G031082E0AtanMagnitude = q11EdgeS003G031082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082E0AtanMagnitude q11EdgeS003G031082E0AtanReduced q11EdgeS003G031082E0AtanShifted q11EdgeS003G031082E0AtanPositive
    q11EdgeS003G031082E0AtanReduced_exact q11EdgeS003G031082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E0AtanMagnitude = N3.frac (3000807624632163777721) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (3000807624632163777721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2440544943807163777720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082E0AtanShifted.lo = N3.frac (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a33a9795e5477cb
  have hBridge24 : q11EdgeS003G031082E0AtanShifted.hi = N3.frac (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_32e439b901564bce
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (36914235657453415706245738048753212874270972178050528587935814545734496226485486676809904824910267573515901882722112337592018900192646545351341530815702693335496120476311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082E0AtanShifted.hi) = N3.frac (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (36914235657271519864334595369464072754911223721738546080216871048081232897315821309870655265183933536497820571720749495956927144153773188456233959944133480764221479837033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082E0AtanShifted.lo) = N3.frac (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082E0AtanPositive.lo = N3.frac (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb997487300610db
  have hBridge46 : q11EdgeS003G031082E0AtanPositive.hi = N3.frac (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fe617628810aea0
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082E0AtanShifted.hi) = q11EdgeS003G031082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082E0AtanShifted.lo) = q11EdgeS003G031082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082E0AtanValue_exact : atanI q11EdgeS003G031082E0AtanArgument = q11EdgeS003G031082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082E0AtanArgument q11EdgeS003G031082E0AtanMagnitude q11EdgeS003G031082E0AtanPositive q11EdgeS003G031082E0AtanValue
    q11EdgeS003G031082E0AtanMagnitude_exact q11EdgeS003G031082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E0AtanArgument = N3.frac (3000807624632163777721) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (3000807624632163777721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000807624632163777721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082E0AtanPositive.lo = N3.frac (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb997487300610db
  have hBridge10 : q11EdgeS003G031082E0AtanPositive.hi = N3.frac (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fe617628810aea0
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1524162246331 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35170326943514660225941712270306716992321687145094224831884175141219755816914881605937977252985988131099700028988800989951215255028202709141327482531972440225656428560384 rfl
  have hInt13 : (277231990721405320865653250501938497967328322715774430150776510848588110573979759262434424977876833005459206976840782280602279269562834349384766487557438367638420434050409 : Int) * 1099511627776 < ((1524162246331 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164821372183929066085288932659162689219156504266594486976756856320220059258834583081449312933673561509283452486372992899222763858889722000720846352732027559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS003G031082E0AtanPositive.lo) = N3.frac (1524162246331) 1099511627776 := root129_rdn_cert (1524162246331 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1524162246333 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 35175222140943377218617894488922498895210542166972320509905337142104878448908631490112150509139613942487663599391426418656732937192854136934119273978571359772639003410431 rfl
  have hInt17 : (277231990721587216708564351676864856718244224396733759689552845303299817462192629786680873612981914365914224738775442870439286788178516675725743953998597203759005943866007 : Int) * 1099511627776 ≤ (1524162246333 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164816476986500349092612750440546907316267649244716391298735694319334936626840833197275139677519935697895488915970367470517246176725070572928054561285428640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS003G031082E0AtanPositive.hi) = N3.frac (1524162246333) 1099511627776 := root129_rup_cert (1524162246333 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082E0AtanValue.lo = N3.frac (1524162246331) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G031082E0AtanValue.hi = N3.frac (1524162246333) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1524162246331 : Int) * 1099511627776 = (1524162246331 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082E0AtanPositive.lo) = q11EdgeS003G031082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1524162246333 : Int) * 1099511627776 = (1524162246333 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082E0AtanPositive.hi) = q11EdgeS003G031082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082E0 : EV := ⟨⟨((145016836639 : Rat) / 549755813888), ((145016837291 : Rat) / 549755813888)⟩, ⟨((1880775078107 : Rat) / 2199023255552), ((1880775079233 : Rat) / 2199023255552)⟩, ⟨((1524162246331 : Rat) / 1099511627776), ((1524162246333 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G031082E0AtU_exact : edge q11EdgeS003G031082E0U q11EdgeS003G031082Y = q11EdgeS003G031082E0 := by
  refine q11Edge082_exact q11EdgeS003G031082E0U q11EdgeS003G031082Y q11EdgeS003G031082E0LogArgument q11EdgeS003G031082E0AtanArgument q11EdgeS003G031082E0LogValue q11EdgeS003G031082E0AtanValue q11EdgeS003G031082E0
    q11EdgeS003G031082E0LogArgument_exact q11EdgeS003G031082E0AtanArgument_exact q11EdgeS003G031082E0LogValue_exact q11EdgeS003G031082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082E0U = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge5 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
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
  have hInt17 : 0 < (1297885322022877645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297885322022877644999 rfl
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (3000807624632163777721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3000807624632163777721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082E0LogValue.lo = N3.frac (1880775078107) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082E0LogValue.hi = N3.frac (1880775079233) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1880775078107 : Int) * (2199023255552 : Int) = (1880775078107 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.lo) = N3.frac (1880775078107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1880775079233 : Int) * (2199023255552 : Int) = (1880775079233 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.hi) = N3.frac (1880775079233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082E0AtanValue.lo = N3.frac (1524162246331) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G031082E0AtanValue.hi = N3.frac (1524162246333) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1880775078107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-318248177445 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.lo) - (1 : Rat)) = N3.frac (-318248177445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3000807624632163777721 : Int) * (-318248177445 : Int) * (570816001233580856226252587008000 : Int) = (-191000311480449162157290869140569 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.lo) - (1 : Rat))) = N3.frac (-191000311480449162157290869140569) (570816001233580856226252587008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (1524162246331 : Int) * (4459500009637350439267598336 : Int) = (2668535081692687750947109375 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.lo) = N3.frac (2668535081692687750947109375) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-191000311480449162157290869140569 : Int) * 4459500009637350439267598336 + (2668535081692687750947109375 : Int) * 570816001233580856226252587008000) * (570816001233580856226252587008000 : Int) = (150572178976214869963939130859431 : Int) * 570816001233580856226252587008000 * 4459500009637350439267598336 := rfl
  have hBridge57 : ((q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.lo)) = N3.frac (150572178976214869963939130859431) (570816001233580856226252587008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1880775079233 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-318248176319 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.hi) - (1 : Rat)) = N3.frac (-318248176319) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3000807624632163777721 : Int) * (-318248176319 : Int) * (2854080006167904281131262935040000 : Int) = (-955001554023336425450637931988999 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.hi) - (1 : Rat))) = N3.frac (-955001554023336425450637931988999) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (1524162246333 : Int) * (4459500009637350439267598336 : Int) = (2668535081696189392702265625 : Int) * 259577064404575529 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.hi) = N3.frac (2668535081696189392702265625) (4459500009637350439267598336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4459500009637350439267598336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (20832700774948206431615057920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-955001554023336425450637931988999 : Int) * 4459500009637350439267598336 + (2668535081696189392702265625 : Int) * 2854080006167904281131262935040000) * (20832700774948206431615057920000 : Int) = (5495335023811859750940234073073 : Int) * 2854080006167904281131262935040000 * 4459500009637350439267598336 := rfl
  have hBridge77 : ((q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.hi)) = N3.frac (5495335023811859750940234073073) (20832700774948206431615057920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (570816001233580856226252587008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (290033673278 : Int) * 570816001233580856226252587008000 ≤ (150572178976214869963939130859431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282381844466449325655113078931456 rfl
  have hInt80 : (150572178976214869963939130859431 : Int) * 1099511627776 < ((290033673278 : Int)+1) * 570816001233580856226252587008000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288434156767131530571139508076543 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.lo))) = N3.frac (290033673278) 1099511627776 := root129_rdn_cert (290033673278 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (20832700774948206431615057920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((290033674582 : Int)-1) * 20832700774948206431615057920000 < (5495335023811859750940234073073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1167013813461773146206028955647 rfl
  have hInt84 : (5495335023811859750940234073073 : Int) * 1099511627776 ≤ (290033674582 : Int) * 20832700774948206431615057920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19665686961486433285409028964352 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.hi))) = N3.frac (290033674582) 1099511627776 := root129_rup_cert (290033674582 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082E0.g.lo = N3.frac (145016836639) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (290033673278 : Int) * 549755813888 = (145016836639 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.lo))) = q11EdgeS003G031082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082E0.g.hi = N3.frac (145016837291) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (290033674582 : Int) * 549755813888 = (145016837291 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082E0AtanValue.hi))) = q11EdgeS003G031082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082E0.l.lo = N3.frac (1880775078107) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1880775078107 : Int) * 2199023255552 = (1880775078107 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.lo) = q11EdgeS003G031082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082E0.l.hi = N3.frac (1880775079233) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1880775079233 : Int) * 2199023255552 = (1880775079233 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082E0LogValue.hi) = q11EdgeS003G031082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082E0.a.lo = N3.frac (1524162246331) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1524162246331 : Int) * 1099511627776 = (1524162246331 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G031082E0AtanValue.lo = q11EdgeS003G031082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082E0.a.hi = N3.frac (1524162246333) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1524162246333 : Int) * 1099511627776 = (1524162246333 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G031082E0AtanValue.hi = q11EdgeS003G031082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082E0_exact : edge (q11EdgeS003G031082X) q11EdgeS003G031082Y = q11EdgeS003G031082E0 := by
  rw [q11EdgeS003G031082E0U_exact]
  exact q11EdgeS003G031082E0AtU_exact

end Li2Lean.P0.Q11Data
end
