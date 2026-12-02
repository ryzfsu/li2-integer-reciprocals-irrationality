/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G012.Coordinates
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
def q11EdgeS003G012082E0U : Rat := ((12022503430337116356721 : Rat) / 5063226162868732645000)
def q11EdgeS003G012082E0LogArgument : Rat := ((146198410335967334328310799544028840521871841 : Rat) / 25636259176358429956649613388488696025000000)
def q11EdgeS003G012082E0AtanArgument : Rat := ((12022503430337116356721 : Rat) / 1287564213350000000000)
theorem q11EdgeS003G012082E0U_exact : q11EdgeS003G012082X = q11EdgeS003G012082E0U := by
  have hBridge1 : q11EdgeS003G012082X = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082E0U = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12022503430337116356721 : Int) * 5063226162868732645000 = (12022503430337116356721 : Int) * 5063226162868732645000 := rfl
  have hBridge6 : q11EdgeS003G012082X = q11EdgeS003G012082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G012082E0LogArgument_exact : q11EdgeS003G012082E0U ^ 2 + q11EdgeS003G012082Y ^ 2 = q11EdgeS003G012082E0LogArgument := by
  have hBridge1 : q11EdgeS003G012082E0U = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hInt2 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12022503430337116356721 : Int) * (12022503430337116356721 : Int) * (25636259176358429956649613388488696025000000 : Int) = (144540588732467730010088299544028840521871841 : Int) * 5063226162868732645000 * 5063226162868732645000 := rfl
  have hBridge6 : (q11EdgeS003G012082E0U * q11EdgeS003G012082E0U) = N3.frac (144540588732467730010088299544028840521871841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0U ^ 2) = (q11EdgeS003G012082E0U * q11EdgeS003G012082E0U) := pow_two q11EdgeS003G012082E0U
  have hBridge8 : (q11EdgeS003G012082E0U ^ 2) = N3.frac (144540588732467730010088299544028840521871841) (25636259176358429956649613388488696025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt10 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257512842670000000 : Int) * (257512842670000000 : Int) * (1025450367054337198265984535539547841 : Int) = (66312864139984172728900000000000000 : Int) * 1012645232573746529 * 1012645232573746529 := rfl
  have hBridge14 : (q11EdgeS003G012082Y * q11EdgeS003G012082Y) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G012082Y ^ 2) = (q11EdgeS003G012082Y * q11EdgeS003G012082Y) := pow_two q11EdgeS003G012082Y
  have hBridge16 : (q11EdgeS003G012082Y ^ 2) = N3.frac (66312864139984172728900000000000000) (1025450367054337198265984535539547841) := hBridge15.trans hBridge14
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1025450367054337198265984535539547841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144540588732467730010088299544028840521871841 : Int) * 1025450367054337198265984535539547841 + (66312864139984172728900000000000000 : Int) * 25636259176358429956649613388488696025000000) * (25636259176358429956649613388488696025000000 : Int) = (146198410335967334328310799544028840521871841 : Int) * 25636259176358429956649613388488696025000000 * 1025450367054337198265984535539547841 := rfl
  have hBridge21 : ((q11EdgeS003G012082E0U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = N3.frac (146198410335967334328310799544028840521871841) (25636259176358429956649613388488696025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G012082E0LogArgument = N3.frac (146198410335967334328310799544028840521871841) (25636259176358429956649613388488696025000000) := rfl
  have hInt23 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146198410335967334328310799544028840521871841 : Int) * 25636259176358429956649613388488696025000000 = (146198410335967334328310799544028840521871841 : Int) * 25636259176358429956649613388488696025000000 := rfl
  have hBridge26 : ((q11EdgeS003G012082E0U ^ 2) + (q11EdgeS003G012082Y ^ 2)) = q11EdgeS003G012082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G012082E0AtanArgument_exact : q11EdgeS003G012082E0U / q11EdgeS003G012082Y = q11EdgeS003G012082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G012082E0U = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge2 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
  have hInt3 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (257512842670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12022503430337116356721 : Int) * 1012645232573746529 * (1287564213350000000000 : Int) = (12022503430337116356721 : Int) * 5063226162868732645000 * (257512842670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G012082E0U / q11EdgeS003G012082Y) = N3.frac (12022503430337116356721) (1287564213350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G012082E0AtanArgument = N3.frac (12022503430337116356721) (1287564213350000000000) := rfl
  have hInt10 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12022503430337116356721 : Int) * 1287564213350000000000 = (12022503430337116356721 : Int) * 1287564213350000000000 := rfl
  have hBridge13 : (q11EdgeS003G012082E0U / q11EdgeS003G012082Y) = q11EdgeS003G012082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G012082E0LogK : Int := 3
def q11EdgeS003G012082E0LogDown : Rat := ((24493331371 : Rat) / 34359738368)
def q11EdgeS003G012082E0LogUp : Rat := ((783786603873 : Rat) / 1099511627776)
def q11EdgeS003G012082E0LogY : Rat := ((-9866406997 : Rat) / 58853069739)
theorem q11EdgeS003G012082E0LogK_exact : logRed q11EdgeS003G012082E0LogArgument = q11EdgeS003G012082E0LogK := by
  have hBridge1 : q11EdgeS003G012082E0LogArgument = N3.frac (146198410335967334328310799544028840521871841) (25636259176358429956649613388488696025000000) := rfl
  have hInt2 : (25636259176358429956649613388488696025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8602092693183442927435088046562810608569761 : Int) * 146198410335967334328310799544028840521871841 + (-49055997938490969751153198892870117958255982 : Int) * 25636259176358429956649613388488696025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G012082E0LogArgument.num = (146198410335967334328310799544028840521871841 : Int) ∧ q11EdgeS003G012082E0LogArgument.den = (25636259176358429956649613388488696025000000 : Nat) := N3.canonical hInt2 (8602092693183442927435088046562810608569761) (-49055997938490969751153198892870117958255982) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 146198410335967334328310799544028840521871841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (146198410335967334328310799544028840521871841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 146198410335967334328310799544028840521871841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25636259176358429956649613388488696025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25636259176358429956649613388488696025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25636259176358429956649613388488696025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102545036705433719826598453553954784100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146198410335967334328310799544028840521871841 : Int) * 1 * (102545036705433719826598453553954784100000000 : Int) = (146198410335967334328310799544028840521871841 : Int) * 25636259176358429956649613388488696025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G012082E0LogArgument / pow2z (2 : Int)) = N3.frac (146198410335967334328310799544028840521871841) (102545036705433719826598453553954784100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (102545036705433719826598453553954784100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102545036705433719826598453553954784099999999 rfl
  have hInt41 : (4 : Int) * 102545036705433719826598453553954784100000000 < (146198410335967334328310799544028840521871841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28415084186167123678538584416267385165615522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G012082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G012082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G012082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146198410335967334328310799544028840521871841 : Int) - (Nat.log2 25636259176358429956649613388488696025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G012082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G012082E0LogDown_exact : rdn (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK) = q11EdgeS003G012082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogArgument = N3.frac (146198410335967334328310799544028840521871841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205090073410867439653196907107909568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146198410335967334328310799544028840521871841 : Int) * 1 * (205090073410867439653196907107909568200000000 : Int) = (146198410335967334328310799544028840521871841 : Int) * 25636259176358429956649613388488696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK) = N3.frac (146198410335967334328310799544028840521871841) (205090073410867439653196907107909568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205090073410867439653196907107909568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (783786603872 : Int) * 205090073410867439653196907107909568200000000 ≤ (146198410335967334328310799544028840521871841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200068983521501517292491134521249157967855616 rfl
  have hInt18 : (146198410335967334328310799544028840521871841 : Int) * 1099511627776 < ((783786603872 : Int)+1) * 205090073410867439653196907107909568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5021089889365922360705772586660410232144383 rfl
  have hBridge19 : (rdn (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK)) = N3.frac (783786603872) 1099511627776 := root129_rdn_cert (783786603872 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082E0LogDown = N3.frac (24493331371) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783786603872 : Int) * 34359738368 = (24493331371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK)) = q11EdgeS003G012082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082E0LogUp_exact : rup (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK) = q11EdgeS003G012082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G012082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G012082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G012082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogArgument = N3.frac (146198410335967334328310799544028840521871841) (25636259176358429956649613388488696025000000) := rfl
  have hInt10 : (25636259176358429956649613388488696025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205090073410867439653196907107909568200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146198410335967334328310799544028840521871841 : Int) * 1 * (205090073410867439653196907107909568200000000 : Int) = (146198410335967334328310799544028840521871841 : Int) * 25636259176358429956649613388488696025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK) = N3.frac (146198410335967334328310799544028840521871841) (205090073410867439653196907107909568200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205090073410867439653196907107909568200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((783786603873 : Int)-1) * 205090073410867439653196907107909568200000000 < (146198410335967334328310799544028840521871841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200068983521501517292491134521249157967855615 rfl
  have hInt18 : (146198410335967334328310799544028840521871841 : Int) * 1099511627776 ≤ (783786603873 : Int) * 205090073410867439653196907107909568200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5021089889365922360705772586660410232144384 rfl
  have hBridge19 : (rup (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK)) = N3.frac (783786603873) 1099511627776 := root129_rup_cert (783786603873 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G012082E0LogUp = N3.frac (783786603873) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (783786603873 : Int) * 1099511627776 = (783786603873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G012082E0LogArgument / pow2z q11EdgeS003G012082E0LogK)) = q11EdgeS003G012082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G012082E0LogY_exact : logCoordinate q11EdgeS003G012082E0LogDown = q11EdgeS003G012082E0LogY := by
  have hBridge1 : q11EdgeS003G012082E0LogDown = N3.frac (24493331371) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((24493331371 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-9866406997 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS003G012082E0LogDown - (1 : Rat)) = N3.frac (-9866406997) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((24493331371 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (58853069739 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS003G012082E0LogDown + (1 : Rat)) = N3.frac (58853069739) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-9866406997 : Int) * 34359738368 * (58853069739 : Int) = (-9866406997 : Int) * 34359738368 * (58853069739 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G012082E0LogDown - (1 : Rat)) / (q11EdgeS003G012082E0LogDown + (1 : Rat))) = N3.frac (-9866406997) (58853069739) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G012082E0LogDown = ((q11EdgeS003G012082E0LogDown - (1 : Rat)) / (q11EdgeS003G012082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G012082E0LogDown = N3.frac (-9866406997) (58853069739) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt23 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-9866406997 : Int) * 58853069739 = (-9866406997 : Int) * 58853069739 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G012082E0LogDown = q11EdgeS003G012082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G012082E0LogH0 : Rat := ((193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972 : Rat) / 191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385)
def q11EdgeS003G012082E0LogH1 : Rat := ((18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843 : Rat) / 55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185)
def q11EdgeS003G012082E0LogH2 : Rat := ((3265341121151298874985720162695716414117763788613557291538369170272 : Rat) / 15998359487870792850884706797225359714697767252303134391114204490985)
def q11EdgeS003G012082E0LogH3 : Rat := ((134919220771984112741179363285691643671324935 : Rat) / 923777130354676153953540968231482566705879357)
def q11EdgeS003G012082E0LogH4 : Rat := ((4330737319779291981268 : Rat) / 38100521994739572809331)
def q11EdgeS003G012082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082E0LogP1 : Rat := ((97345987030450558009 : Rat) / 3463683817703597528121)
def q11EdgeS003G012082E0LogP2 : Rat := ((9476241190932648249100956249059474044081 : Rat) / 11997105589021768233162869717291981385790641)
def q11EdgeS003G012082E0LogP3 : Rat := ((922474052069950926424324299029753272881303019017318313594729 : Rat) / 41554180487976085326973264408377557700513681174813336080816115561)
def q11EdgeS003G012082E0LogP4 : Rat := ((89799147108728615608693556908001652731344540685150345482148093986257348731134561 : Rat) / 143930542514137348504482312721179992717641567154470975065445938171485417134060683190881)
def q11EdgeS003G012082E0LogP5 : Rat := ((8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049 : Rat) / 498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601)
def q11EdgeS003G012082E0LogP6 : Rat := ((850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441 : Rat) / 1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721)
theorem q11EdgeS003G012082E0LogH6_exact : hsum (q11EdgeS003G012082E0LogY ^ 2) 6 0 = q11EdgeS003G012082E0LogH6 := by
  have hBridge1 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt2 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge6 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge8 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G012082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G012082E0LogH5_exact : hsum (q11EdgeS003G012082E0LogY ^ 2) 5 1 = q11EdgeS003G012082E0LogH5 := by
  have hBridge1 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt2 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge6 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge8 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97345987030450558009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3463683817703597528121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH6)) = q11EdgeS003G012082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 5 0 q11EdgeS003G012082E0LogH6 q11EdgeS003G012082E0LogH5 q11EdgeS003G012082E0LogH6_exact hBridge32
theorem q11EdgeS003G012082E0LogH4_exact : hsum (q11EdgeS003G012082E0LogY ^ 2) 4 2 = q11EdgeS003G012082E0LogH4 := by
  have hBridge1 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt2 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge6 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge8 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogH4 = N3.frac (4330737319779291981268) (38100521994739572809331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38100521994739572809331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97345987030450558009 : Int) * (1 : Int) * (38100521994739572809331 : Int) = (97345987030450558009 : Int) * 3463683817703597528121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH5) = N3.frac (97345987030450558009) (38100521994739572809331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38100521994739572809331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38100521994739572809331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38100521994739572809331 + (97345987030450558009 : Int) * 9) * (38100521994739572809331 : Int) = (4330737319779291981268 : Int) * 9 * 38100521994739572809331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH5)) = N3.frac (4330737319779291981268) (38100521994739572809331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38100521994739572809331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38100521994739572809331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4330737319779291981268 : Int) * 38100521994739572809331 = (4330737319779291981268 : Int) * 38100521994739572809331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH5)) = q11EdgeS003G012082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 4 1 q11EdgeS003G012082E0LogH5 q11EdgeS003G012082E0LogH4 q11EdgeS003G012082E0LogH5_exact hBridge32
theorem q11EdgeS003G012082E0LogH3_exact : hsum (q11EdgeS003G012082E0LogY ^ 2) 3 3 = q11EdgeS003G012082E0LogH3 := by
  have hBridge1 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt2 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge6 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge8 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogH3 = N3.frac (134919220771984112741179363285691643671324935) (923777130354676153953540968231482566705879357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E0LogH4 = N3.frac (4330737319779291981268) (38100521994739572809331) := rfl
  have hInt19 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38100521994739572809331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131968161479239450564791566890211795243697051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97345987030450558009 : Int) * (4330737319779291981268 : Int) * (131968161479239450564791566890211795243697051 : Int) = (421579898963523168055399485068549775375412 : Int) * 3463683817703597528121 * 38100521994739572809331 := rfl
  have hBridge23 : ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH4) = N3.frac (421579898963523168055399485068549775375412) (131968161479239450564791566890211795243697051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131968161479239450564791566890211795243697051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (923777130354676153953540968231482566705879357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 131968161479239450564791566890211795243697051 + (421579898963523168055399485068549775375412 : Int) * 7) * (923777130354676153953540968231482566705879357 : Int) = (134919220771984112741179363285691643671324935 : Int) * 7 * 131968161479239450564791566890211795243697051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH4)) = N3.frac (134919220771984112741179363285691643671324935) (923777130354676153953540968231482566705879357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (923777130354676153953540968231482566705879357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (923777130354676153953540968231482566705879357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134919220771984112741179363285691643671324935 : Int) * 923777130354676153953540968231482566705879357 = (134919220771984112741179363285691643671324935 : Int) * 923777130354676153953540968231482566705879357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH4)) = q11EdgeS003G012082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 3 2 q11EdgeS003G012082E0LogH4 q11EdgeS003G012082E0LogH3 q11EdgeS003G012082E0LogH4_exact hBridge32
theorem q11EdgeS003G012082E0LogH2_exact : hsum (q11EdgeS003G012082E0LogY ^ 2) 2 4 = q11EdgeS003G012082E0LogH2 := by
  have hBridge1 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt2 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge6 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge8 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogH2 = N3.frac (3265341121151298874985720162695716414117763788613557291538369170272) (15998359487870792850884706797225359714697767252303134391114204490985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E0LogH3 = N3.frac (134919220771984112741179363285691643671324935) (923777130354676153953540968231482566705879357) := rfl
  have hInt19 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (923777130354676153953540968231482566705879357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3199671897574158570176941359445071942939553450460626878222840898197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97345987030450558009 : Int) * (134919220771984112741179363285691643671324935 : Int) * (3199671897574158570176941359445071942939553450460626878222840898197 : Int) = (13133844715428060961755760650128894235642067630586082663105654415 : Int) * 3463683817703597528121 * 923777130354676153953540968231482566705879357 := rfl
  have hBridge23 : ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH3) = N3.frac (13133844715428060961755760650128894235642067630586082663105654415) (3199671897574158570176941359445071942939553450460626878222840898197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3199671897574158570176941359445071942939553450460626878222840898197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15998359487870792850884706797225359714697767252303134391114204490985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3199671897574158570176941359445071942939553450460626878222840898197 + (13133844715428060961755760650128894235642067630586082663105654415 : Int) * 5) * (15998359487870792850884706797225359714697767252303134391114204490985 : Int) = (3265341121151298874985720162695716414117763788613557291538369170272 : Int) * 5 * 3199671897574158570176941359445071942939553450460626878222840898197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH3)) = N3.frac (3265341121151298874985720162695716414117763788613557291538369170272) (15998359487870792850884706797225359714697767252303134391114204490985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15998359487870792850884706797225359714697767252303134391114204490985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15998359487870792850884706797225359714697767252303134391114204490985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3265341121151298874985720162695716414117763788613557291538369170272 : Int) * 15998359487870792850884706797225359714697767252303134391114204490985 = (3265341121151298874985720162695716414117763788613557291538369170272 : Int) * 15998359487870792850884706797225359714697767252303134391114204490985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH3)) = q11EdgeS003G012082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 2 3 q11EdgeS003G012082E0LogH3 q11EdgeS003G012082E0LogH2 q11EdgeS003G012082E0LogH3_exact hBridge32
theorem q11EdgeS003G012082E0LogH1_exact : hsum (q11EdgeS003G012082E0LogY ^ 2) 1 5 = q11EdgeS003G012082E0LogH1 := by
  have hBridge1 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt2 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge6 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge8 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogH1 = N3.frac (18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843) (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E0LogH2 = N3.frac (3265341121151298874985720162695716414117763788613557291538369170272) (15998359487870792850884706797225359714697767252303134391114204490985) := rfl
  have hInt19 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15998359487870792850884706797225359714697767252303134391114204490985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97345987030450558009 : Int) * (3265341121151298874985720162695716414117763788613557291538369170272 : Int) * (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) = (317867854429591224546265263401864205865201280719352528928386035240332933732624734308448 : Int) * 3463683817703597528121 * 15998359487870792850884706797225359714697767252303134391114204490985 := rfl
  have hBridge23 : ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH2) = N3.frac (317867854429591224546265263401864205865201280719352528928386035240332933732624734308448) (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 + (317867854429591224546265263401864205865201280719352528928386035240332933732624734308448 : Int) * 3) * (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) = (18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843 : Int) * 3 * 55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH2)) = N3.frac (18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843) (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843 : Int) * 55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 = (18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843 : Int) * 55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH2)) = q11EdgeS003G012082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 1 4 q11EdgeS003G012082E0LogH2 q11EdgeS003G012082E0LogH1 q11EdgeS003G012082E0LogH2_exact hBridge32
theorem q11EdgeS003G012082E0LogH0_exact : hsum (q11EdgeS003G012082E0LogY ^ 2) 0 6 = q11EdgeS003G012082E0LogH0 := by
  have hBridge1 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt2 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge6 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge8 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G012082E0LogH0 = N3.frac (193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972) (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G012082E0LogH1 = N3.frac (18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843) (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185) := rfl
  have hInt19 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (97345987030450558009 : Int) * (18788954143743884282621495395953296604629202398876460995660614767247628132603745743804843 : Int) * (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) = (1829029286392622428788090489521978660026180758655441052271974893517485081223954443047242281197457224146637587 : Int) * 3463683817703597528121 * 55413258867942879174225690397654297196292003354471325400196686196021885596613363028489185 := rfl
  have hBridge23 : ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH1) = N3.frac (1829029286392622428788090489521978660026180758655441052271974893517485081223954443047242281197457224146637587) (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 + (1829029286392622428788090489521978660026180758655441052271974893517485081223954443047242281197457224146637587 : Int) * 1) * (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) = (193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972 : Int) * 1 * 191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH1)) = N3.frac (193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972) (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972 : Int) * 191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 = (193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972 : Int) * 191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G012082E0LogY ^ 2) * q11EdgeS003G012082E0LogH1)) = q11EdgeS003G012082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 0 5 q11EdgeS003G012082E0LogH1 q11EdgeS003G012082E0LogH0 q11EdgeS003G012082E0LogH1_exact hBridge32
theorem q11EdgeS003G012082E0LogP0_exact : (q11EdgeS003G012082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G012082E0LogP0 := by
  have hBridge1 : q11EdgeS003G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G012082E0LogP1_exact : (q11EdgeS003G012082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G012082E0LogP1 := by
  have hBridge1 : q11EdgeS003G012082E0LogP1 = N3.frac (97345987030450558009) (3463683817703597528121) := rfl
  have hBridge2 : q11EdgeS003G012082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt4 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge8 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge10 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (97345987030450558009 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 1 * 3463683817703597528121 := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogP0 * (q11EdgeS003G012082E0LogY ^ 2)) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97345987030450558009 : Int) * 3463683817703597528121 = (97345987030450558009 : Int) * 3463683817703597528121 := rfl
  have hBridge19 : (q11EdgeS003G012082E0LogP0 * (q11EdgeS003G012082E0LogY ^ 2)) = q11EdgeS003G012082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 0 q11EdgeS003G012082E0LogP0 q11EdgeS003G012082E0LogP1 q11EdgeS003G012082E0LogP0_exact hBridge19
theorem q11EdgeS003G012082E0LogP2_exact : (q11EdgeS003G012082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G012082E0LogP2 := by
  have hBridge1 : q11EdgeS003G012082E0LogP2 = N3.frac (9476241190932648249100956249059474044081) (11997105589021768233162869717291981385790641) := rfl
  have hBridge2 : q11EdgeS003G012082E0LogP1 = N3.frac (97345987030450558009) (3463683817703597528121) := rfl
  have hBridge3 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt4 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge8 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge10 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge9.trans hBridge8
  have hInt11 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11997105589021768233162869717291981385790641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97345987030450558009 : Int) * (97345987030450558009 : Int) * (11997105589021768233162869717291981385790641 : Int) = (9476241190932648249100956249059474044081 : Int) * 3463683817703597528121 * 3463683817703597528121 := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogP1 * (q11EdgeS003G012082E0LogY ^ 2)) = N3.frac (9476241190932648249100956249059474044081) (11997105589021768233162869717291981385790641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11997105589021768233162869717291981385790641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11997105589021768233162869717291981385790641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9476241190932648249100956249059474044081 : Int) * 11997105589021768233162869717291981385790641 = (9476241190932648249100956249059474044081 : Int) * 11997105589021768233162869717291981385790641 := rfl
  have hBridge19 : (q11EdgeS003G012082E0LogP1 * (q11EdgeS003G012082E0LogY ^ 2)) = q11EdgeS003G012082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 1 q11EdgeS003G012082E0LogP1 q11EdgeS003G012082E0LogP2 q11EdgeS003G012082E0LogP1_exact hBridge19
theorem q11EdgeS003G012082E0LogP3_exact : (q11EdgeS003G012082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G012082E0LogP3 := by
  have hBridge1 : q11EdgeS003G012082E0LogP3 = N3.frac (922474052069950926424324299029753272881303019017318313594729) (41554180487976085326973264408377557700513681174813336080816115561) := rfl
  have hBridge2 : q11EdgeS003G012082E0LogP2 = N3.frac (9476241190932648249100956249059474044081) (11997105589021768233162869717291981385790641) := rfl
  have hBridge3 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt4 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge8 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge10 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge9.trans hBridge8
  have hInt11 : (11997105589021768233162869717291981385790641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41554180487976085326973264408377557700513681174813336080816115561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9476241190932648249100956249059474044081 : Int) * (97345987030450558009 : Int) * (41554180487976085326973264408377557700513681174813336080816115561 : Int) = (922474052069950926424324299029753272881303019017318313594729 : Int) * 11997105589021768233162869717291981385790641 * 3463683817703597528121 := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogP2 * (q11EdgeS003G012082E0LogY ^ 2)) = N3.frac (922474052069950926424324299029753272881303019017318313594729) (41554180487976085326973264408377557700513681174813336080816115561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41554180487976085326973264408377557700513681174813336080816115561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41554180487976085326973264408377557700513681174813336080816115561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (922474052069950926424324299029753272881303019017318313594729 : Int) * 41554180487976085326973264408377557700513681174813336080816115561 = (922474052069950926424324299029753272881303019017318313594729 : Int) * 41554180487976085326973264408377557700513681174813336080816115561 := rfl
  have hBridge19 : (q11EdgeS003G012082E0LogP2 * (q11EdgeS003G012082E0LogY ^ 2)) = q11EdgeS003G012082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 2 q11EdgeS003G012082E0LogP2 q11EdgeS003G012082E0LogP3 q11EdgeS003G012082E0LogP2_exact hBridge19
theorem q11EdgeS003G012082E0LogP4_exact : (q11EdgeS003G012082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G012082E0LogP4 := by
  have hBridge1 : q11EdgeS003G012082E0LogP4 = N3.frac (89799147108728615608693556908001652731344540685150345482148093986257348731134561) (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881) := rfl
  have hBridge2 : q11EdgeS003G012082E0LogP3 = N3.frac (922474052069950926424324299029753272881303019017318313594729) (41554180487976085326973264408377557700513681174813336080816115561) := rfl
  have hBridge3 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt4 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge8 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge10 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge9.trans hBridge8
  have hInt11 : (41554180487976085326973264408377557700513681174813336080816115561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (922474052069950926424324299029753272881303019017318313594729 : Int) * (97345987030450558009 : Int) * (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 : Int) = (89799147108728615608693556908001652731344540685150345482148093986257348731134561 : Int) * 41554180487976085326973264408377557700513681174813336080816115561 * 3463683817703597528121 := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogP3 * (q11EdgeS003G012082E0LogY ^ 2)) = N3.frac (89799147108728615608693556908001652731344540685150345482148093986257348731134561) (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89799147108728615608693556908001652731344540685150345482148093986257348731134561 : Int) * 143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 = (89799147108728615608693556908001652731344540685150345482148093986257348731134561 : Int) * 143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 := rfl
  have hBridge19 : (q11EdgeS003G012082E0LogP3 * (q11EdgeS003G012082E0LogY ^ 2)) = q11EdgeS003G012082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 3 q11EdgeS003G012082E0LogP3 q11EdgeS003G012082E0LogP4 q11EdgeS003G012082E0LogP3_exact hBridge19
theorem q11EdgeS003G012082E0LogP5_exact : (q11EdgeS003G012082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G012082E0LogP5 := by
  have hBridge1 : q11EdgeS003G012082E0LogP5 = N3.frac (8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049) (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601) := rfl
  have hBridge2 : q11EdgeS003G012082E0LogP4 = N3.frac (89799147108728615608693556908001652731344540685150345482148093986257348731134561) (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881) := rfl
  have hBridge3 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt4 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge8 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge10 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge9.trans hBridge8
  have hInt11 : (143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89799147108728615608693556908001652731344540685150345482148093986257348731134561 : Int) * (97345987030450558009 : Int) * (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 : Int) = (8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049 : Int) * 143930542514137348504482312721179992717641567154470975065445938171485417134060683190881 * 3463683817703597528121 := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogP4 * (q11EdgeS003G012082E0LogY ^ 2)) = N3.frac (8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049) (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049 : Int) * 498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 = (8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049 : Int) * 498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 := rfl
  have hBridge19 : (q11EdgeS003G012082E0LogP4 * (q11EdgeS003G012082E0LogY ^ 2)) = q11EdgeS003G012082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 4 q11EdgeS003G012082E0LogP4 q11EdgeS003G012082E0LogP5 q11EdgeS003G012082E0LogP4_exact hBridge19
theorem q11EdgeS003G012082E0LogP6_exact : (q11EdgeS003G012082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G012082E0LogP6 := by
  have hBridge1 : q11EdgeS003G012082E0LogP6 = N3.frac (850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441) (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721) := rfl
  have hBridge2 : q11EdgeS003G012082E0LogP5 = N3.frac (8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049) (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601) := rfl
  have hBridge3 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hInt4 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge8 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge10 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge9.trans hBridge8
  have hInt11 : (498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8741586609791817539764945417580875082095627152821296853049328289251527658092804916696662494115249049 : Int) * (97345987030450558009 : Int) * (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 : Int) = (850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441 : Int) * 498529890979517201664326077639523245239660502517913243289162013762444998476757445966542118441093366408264601 * 3463683817703597528121 := rfl
  have hBridge15 : (q11EdgeS003G012082E0LogP5 * (q11EdgeS003G012082E0LogY ^ 2)) = N3.frac (850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441) (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441 : Int) * 1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 = (850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441 : Int) * 1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 := rfl
  have hBridge19 : (q11EdgeS003G012082E0LogP5 * (q11EdgeS003G012082E0LogY ^ 2)) = q11EdgeS003G012082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0LogY ^ 2) 5 q11EdgeS003G012082E0LogP5 q11EdgeS003G012082E0LogP6 q11EdgeS003G012082E0LogP5_exact hBridge19
def q11EdgeS003G012082E0LogPositive : QI := ⟨((957101205229 : Rat) / 549755813888), ((957101205417 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082E0LogPositive_exact : logPos q11EdgeS003G012082E0LogArgument q11EdgeS003G012082E0LogK = q11EdgeS003G012082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G012082E0LogArgument q11EdgeS003G012082E0LogK q11EdgeS003G012082E0LogDown q11EdgeS003G012082E0LogUp q11EdgeS003G012082E0LogY q11EdgeS003G012082E0LogH0 q11EdgeS003G012082E0LogP6 q11EdgeS003G012082E0LogPositive
    q11EdgeS003G012082E0LogDown_exact q11EdgeS003G012082E0LogUp_exact q11EdgeS003G012082E0LogY_exact q11EdgeS003G012082E0LogH0_exact q11EdgeS003G012082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E0LogDown = N3.frac (24493331371) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G012082E0LogUp = N3.frac (783786603873) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G012082E0LogY = N3.frac (-9866406997) (58853069739) := rfl
  have hBridge7 : q11EdgeS003G012082E0LogH0 = N3.frac (193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972) (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385) := rfl
  have hBridge8 : q11EdgeS003G012082E0LogP6 = N3.frac (850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441) (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (24493331371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24493331370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G012082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (58853069739 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58853069738 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-9866406997 : Int) * 1 < (0 : Int) * 58853069739 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9866406996 rfl
  have hBridge16 : q11EdgeS003G012082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G012082E0LogY) = N3.frac (9866406997) (58853069739) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-9866406997) (58853069739))
  have hInt18 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-9866406997 : Int) * (193763037313506745069553630380738428077295474228052039718599350192058809494775571140165957881018403291328508972 : Int) * (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 : Int) = (-1911744987109955032160939190455269400808609323760085818359710539774582331834743730042004674578487267719331430346918077084 : Int) * 58853069739 * 191934008027114122640765539891216449417269293469396598666327375298541324413551616697118715599820946067181871385 := rfl
  have hBridge22 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0) = N3.frac (-1911744987109955032160939190455269400808609323760085818359710539774582331834743730042004674578487267719331430346918077084) (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1911744987109955032160939190455269400808609323760085818359710539774582331834743730042004674578487267719331430346918077084 : Int) * (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 : Int) = (-3823489974219910064321878380910538801617218647520171636719421079549164663669487460084009349156974535438662860693836154168 : Int) * 1 * 11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) = N3.frac (-3823489974219910064321878380910538801617218647520171636719421079549164663669487460084009349156974535438662860693836154168) (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101624533229766633966304903112988417952608356791419030629168392069598232526283449990703824828180298568417019803752694765742246547024587497819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9866406997 : Int) * (850958376742354533084493747083693571853070018711724508682301229838599170745181006358912264516922744359467375298056583441 : Int) * (101624533229766633966304903112988417952608356791419030629168392069598232526283449990703824828180298568417019803752694765742246547024587497819 : Int) = (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677 : Int) * 58853069739 * 1726749916027292408865471619864121119546422454988929063195494773061496508089281300058030008346652617219345616091087526368906344721 := rfl
  have hBridge32 : ((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) = N3.frac (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677) (101624533229766633966304903112988417952608356791419030629168392069598232526283449990703824828180298568417019803752694765742246547024587497819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (58853069739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-9866406997 : Int) * (-9866406997 : Int) * (3463683817703597528121 : Int) = (97345987030450558009 : Int) * 58853069739 * 58853069739 := rfl
  have hBridge37 : (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) = N3.frac (97345987030450558009) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G012082E0LogY ^ 2) = (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogY) := pow_two q11EdgeS003G012082E0LogY
  have hBridge39 : (q11EdgeS003G012082E0LogY ^ 2) = N3.frac (97345987030450558009) (3463683817703597528121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3463683817703597528121 - (97345987030450558009 : Int) * 1) * (3463683817703597528121 : Int) = (3366337830673146970112 : Int) * 1 * 3463683817703597528121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2)) = N3.frac (3366337830673146970112) (3463683817703597528121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (101624533229766633966304903112988417952608356791419030629168392069598232526283449990703824828180298568417019803752694765742246547024587497819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3463683817703597528121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (98768400564539908791427584019481395309389574611857065835666809235728292531451841361455332971247168492716298601749000024915038278315375853568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3366337830673146970112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677 : Int) * 3463683817703597528121 * (98768400564539908791427584019481395309389574611857065835666809235728292531451841361455332971247168492716298601749000024915038278315375853568 : Int) = (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677 : Int) * 101624533229766633966304903112988417952608356791419030629168392069598232526283449990703824828180298568417019803752694765742246547024587497819 * (3366337830673146970112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))) = N3.frac (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677) (98768400564539908791427584019481395309389574611857065835666809235728292531451841361455332971247168492716298601749000024915038278315375853568) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98768400564539908791427584019481395309389574611857065835666809235728292531451841361455332971247168492716298601749000024915038278315375853568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677 : Int) * (49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 : Int) = (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677 : Int) * 1 * 98768400564539908791427584019481395309389574611857065835666809235728292531451841361455332971247168492716298601749000024915038278315375853568 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2)))) = N3.frac (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677) (49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G012082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G012082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G012082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G012082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((783786603873 : Int) * 34359738368 - (24493331371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge71 : (q11EdgeS003G012082E0LogUp - q11EdgeS003G012082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (783786603872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (24493331371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 34359738368 * (783786603872 : Int) = (1 : Int) * 1099511627776 * (24493331371 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G012082E0LogUp - q11EdgeS003G012082E0LogDown) / q11EdgeS003G012082E0LogDown) = N3.frac (1) (783786603872) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (19012917108673932442349809923750168597057493112782485173365860777877696312304479462080151596965079934847887480836682504796144868575709851811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3823489974219910064321878380910538801617218647520171636719421079549164663669487460084009349156974535438662860693836154168 : Int) * 49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 - (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677 : Int) * 11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515) * (19012917108673932442349809923750168597057493112782485173365860777877696312304479462080151596965079934847887480836682504796144868575709851811840 : Int) = (-6435579475940411487804020570570466121689978365028310954575304810806621287781908401924234189131028992756441806381303793558162977961391603734053 : Int) * 11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 * 49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) = N3.frac (-6435579475940411487804020570570466121689978365028310954575304810806621287781908401924234189131028992756441806381303793558162977961391603734053) (19012917108673932442349809923750168597057493112782485173365860777877696312304479462080151596965079934847887480836682504796144868575709851811840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G012082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (19012917108673932442349809923750168597057493112782485173365860777877696312304479462080151596965079934847887480836682504796144868575709851811840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1813213072650330776438694946646706447320699034956215398155771329677362090330551096160903129288204186901844738086384058456053244454928384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6435579475940411487804020570570466121689978365028310954575304810806621287781908401924234189131028992756441806381303793558162977961391603734053 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 19012917108673932442349809923750168597057493112782485173365860777877696312304479462080151596965079934847887480836682504796144868575709851811840) * (1813213072650330776438694946646706447320699034956215398155771329677362090330551096160903129288204186901844738086384058456053244454928384000000000000000000000 : Int) = (3156725901446479721830408453365423539919964845486766627281358063051668058907380316746860761759211804050196083956152289539707224196279895013893062498396673259 : Int) * 19012917108673932442349809923750168597057493112782485173365860777877696312304479462080151596965079934847887480836682504796144868575709851811840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) + ((q11EdgeS003G012082E0LogK : Rat) * L2.lo)) = N3.frac (3156725901446479721830408453365423539919964845486766627281358063051668058907380316746860761759211804050196083956152289539707224196279895013893062498396673259) (1813213072650330776438694946646706447320699034956215398155771329677362090330551096160903129288204186901844738086384058456053244454928384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3823489974219910064321878380910538801617218647520171636719421079549164663669487460084009349156974535438662860693836154168 : Int) * 49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 + (8395901682446528831479517098429302601935052288548279618399444104141260038918651585171073459938881389856691194833970435364196736677 : Int) * 11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515) * (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 : Int) = (-2145193156491855730773397790110412651966471787179440230797709834879683109197712723985624156183100809534501045397217191178668580910320038830921 : Int) * 11295905559705533262688773163565748171098515639497655283558759409449878510684176574151724609558369354804812455817933518515 * 49384200282269954395713792009740697654694787305928532917833404617864146265725920680727666485623584246358149300874500012457519139157687926784 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) = N3.frac (-2145193156491855730773397790110412651966471787179440230797709834879683109197712723985624156183100809534501045397217191178668580910320038830921) (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (783786603872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2145193156491855730773397790110412651966471787179440230797709834879683109197712723985624156183100809534501045397217191178668580910320038830921 : Int) * 783786603872 + (1 : Int) * 6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280) * (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 : Int) = (-2145193156483769806613791149984831242339158895989333574620078675661088696171392807059863868687988980177825784500221309518476669344932682916681 : Int) * 6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 * 783786603872 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) + ((q11EdgeS003G012082E0LogUp - q11EdgeS003G012082E0LogDown) / q11EdgeS003G012082E0LogDown)) = N3.frac (-2145193156483769806613791149984831242339158895989333574620078675661088696171392807059863868687988980177825784500221309518476669344932682916681) (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G012082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (604404357550110258812898315548902149106899678318738466051923776559120696776850365386967709762734728967281579362128019485351081484976128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2145193156483769806613791149984831242339158895989333574620078675661088696171392807059863868687988980177825784500221309518476669344932682916681 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280) * (604404357550110258812898315548902149106899678318738466051923776559120696776850365386967709762734728967281579362128019485351081484976128000000000000000000000 : Int) = (1052241967355109573237104721574879256246907605649403850752131601536635129297780348244026132368349973584702459874966892762856707749604780656155832723900954887 : Int) * 6337639036224644147449936641250056199019164370927495057788620259292565437434826487360050532321693311615962493612227501598714956191903283937280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) + ((q11EdgeS003G012082E0LogUp - q11EdgeS003G012082E0LogDown) / q11EdgeS003G012082E0LogDown)) + ((q11EdgeS003G012082E0LogK : Rat) * L2.hi)) = N3.frac (1052241967355109573237104721574879256246907605649403850752131601536635129297780348244026132368349973584702459874966892762856707749604780656155832723900954887) (604404357550110258812898315548902149106899678318738466051923776559120696776850365386967709762734728967281579362128019485351081484976128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1813213072650330776438694946646706447320699034956215398155771329677362090330551096160903129288204186901844738086384058456053244454928384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1914202410458 : Int) * 1813213072650330776438694946646706447320699034956215398155771329677362090330551096160903129288204186901844738086384058456053244454928384000000000000000000000 ≤ (3156725901446479721830408453365423539919964845486766627281358063051668058907380316746860761759211804050196083956152289539707224196279895013893062498396673259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 860025064755501039898236145056975551109183790325806413187684695669545815508429198178631680385497190789718755830849465702845699865307410405827605146300841984 rfl
  have hInt115 : (3156725901446479721830408453365423539919964845486766627281358063051668058907380316746860761759211804050196083956152289539707224196279895013893062498396673259 : Int) * 1099511627776 < ((1914202410458 : Int)+1) * 1813213072650330776438694946646706447320699034956215398155771329677362090330551096160903129288204186901844738086384058456053244454928384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953188007894829736540458801589730896211515244630408984968086634007816274822121897982271448902706996112125982255534592753207544589620973594172394853699158015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) + ((q11EdgeS003G012082E0LogK : Rat) * L2.lo))) = N3.frac (1914202410458) 1099511627776 := root129_rdn_cert (1914202410458 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (604404357550110258812898315548902149106899678318738466051923776559120696776850365386967709762734728967281579362128019485351081484976128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1914202410834 : Int)-1) * 604404357550110258812898315548902149106899678318738466051923776559120696776850365386967709762734728967281579362128019485351081484976128000000000000000000000 < (1052241967355109573237104721574879256246907605649403850752131601536635129297780348244026132368349973584702459874966892762856707749604780656155832723900954887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445597276154157720377493779851395981849369588673958660292662787112956473262789080854672867137563876418900459758772583663132312867742368973106888406112141311 rfl
  have hInt119 : (1052241967355109573237104721574879256246907605649403850752131601536635129297780348244026132368349973584702459874966892762856707749604780656155832723900954887 : Int) * 1099511627776 ≤ (1914202410834 : Int) * 604404357550110258812898315548902149106899678318738466051923776559120696776850365386967709762734728967281579362128019485351081484976128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158807081395952538435404535697506167257530089644779805759260989446164223514061284532294842625170852548381119603355435822218768617233759026893111593887858688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) + ((q11EdgeS003G012082E0LogUp - q11EdgeS003G012082E0LogDown) / q11EdgeS003G012082E0LogDown)) + ((q11EdgeS003G012082E0LogK : Rat) * L2.hi))) = N3.frac (1914202410834) 1099511627776 := root129_rup_cert (1914202410834 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G012082E0LogPositive.lo = N3.frac (957101205229) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G012082E0LogPositive.hi = N3.frac (957101205417) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1914202410458 : Int) * 549755813888 = (957101205229 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) + ((q11EdgeS003G012082E0LogK : Rat) * L2.lo))) = q11EdgeS003G012082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1914202410834 : Int) * 549755813888 = (957101205417 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G012082E0LogY * q11EdgeS003G012082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G012082E0LogY) * q11EdgeS003G012082E0LogP6) / ((1 : Rat) - (q11EdgeS003G012082E0LogY ^ 2))))) + ((q11EdgeS003G012082E0LogUp - q11EdgeS003G012082E0LogDown) / q11EdgeS003G012082E0LogDown)) + ((q11EdgeS003G012082E0LogK : Rat) * L2.hi))) = q11EdgeS003G012082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G012082E0LogValue : QI := ⟨((957101205229 : Rat) / 549755813888), ((957101205417 : Rat) / 549755813888)⟩
theorem q11EdgeS003G012082E0LogValue_exact : logI q11EdgeS003G012082E0LogArgument = q11EdgeS003G012082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G012082E0LogArgument q11EdgeS003G012082E0LogK q11EdgeS003G012082E0LogPositive q11EdgeS003G012082E0LogValue q11EdgeS003G012082E0LogK_exact q11EdgeS003G012082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E0LogArgument = N3.frac (146198410335967334328310799544028840521871841) (25636259176358429956649613388488696025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25636259176358429956649613388488696025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25636259176358429956649613388488696024999999 rfl
  have hInt7 : (0 : Int) * 25636259176358429956649613388488696025000000 < (146198410335967334328310799544028840521871841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146198410335967334328310799544028840521871840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G012082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082E0LogPositive.lo = N3.frac (957101205229) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G012082E0LogPositive.hi = N3.frac (957101205417) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G012082E0LogValue.lo = N3.frac (957101205229) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G012082E0LogValue.hi = N3.frac (957101205417) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (957101205229 : Int) * 549755813888 = (957101205229 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G012082E0LogPositive.lo = q11EdgeS003G012082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (957101205417 : Int) * 549755813888 = (957101205417 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G012082E0LogPositive.hi = q11EdgeS003G012082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G012082E0AtanMagnitude : Rat := ((12022503430337116356721 : Rat) / 1287564213350000000000)
def q11EdgeS003G012082E0AtanReduced : Rat := ((1287564213350000000000 : Rat) / 12022503430337116356721)
def q11EdgeS003G012082E0AtanRatio : Rat := ((1287564213350000000000 : Rat) / 12022503430337116356721)
def q11EdgeS003G012082E0AtanDown : Rat := ((117753497205 : Rat) / 1099511627776)
def q11EdgeS003G012082E0AtanUp : Rat := ((58876748603 : Rat) / 549755813888)
def q11EdgeS003G012082E0AtanIndex : Nat := 0
theorem q11EdgeS003G012082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G012082E0AtanArgument = q11EdgeS003G012082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G012082E0AtanArgument = N3.frac (12022503430337116356721) (1287564213350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (0 : Int) * 1287564213350000000000 ≤ (12022503430337116356721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12022503430337116356721 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G012082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G012082E0AtanMagnitude = N3.frac (12022503430337116356721) (1287564213350000000000) := rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12022503430337116356721 : Int) * 1287564213350000000000 = (12022503430337116356721 : Int) * 1287564213350000000000 := rfl
  have hBridge11 : q11EdgeS003G012082E0AtanArgument = q11EdgeS003G012082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G012082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G012082E0AtanMagnitude = q11EdgeS003G012082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G012082E0AtanMagnitude = N3.frac (12022503430337116356721) (1287564213350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt5 : (1 : Int) * 1287564213350000000000 < (12022503430337116356721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10734939216987116356720 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1287564213350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1287564213350000000000 * (12022503430337116356721 : Int) = (1287564213350000000000 : Int) * 1 * (12022503430337116356721 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G012082E0AtanMagnitude) = N3.frac (1287564213350000000000) (12022503430337116356721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G012082E0AtanReduced = N3.frac (1287564213350000000000) (12022503430337116356721) := rfl
  have hInt14 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1287564213350000000000 : Int) * 12022503430337116356721 = (1287564213350000000000 : Int) * 12022503430337116356721 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G012082E0AtanMagnitude) = q11EdgeS003G012082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G012082E0AtanIndex_exact : atIdx q11EdgeS003G012082E0AtanReduced = q11EdgeS003G012082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G012082E0AtanReduced = N3.frac (1287564213350000000000) (12022503430337116356721) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12022503430337116356721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12022503430337116356720 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1287564213350000000000 : Int) * 8 < (1 : Int) * 12022503430337116356721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1721989723537116356720 rfl
  have hBridge13 : q11EdgeS003G012082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G012082E0AtanIndex]
theorem q11EdgeS003G012082E0AtanRatio_exact : (q11EdgeS003G012082E0AtanReduced - (q11EdgeS003G012082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G012082E0AtanReduced * ((q11EdgeS003G012082E0AtanIndex : Rat) / 4)) = q11EdgeS003G012082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G012082E0AtanReduced = N3.frac (1287564213350000000000) (12022503430337116356721) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G012082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G012082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G012082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1287564213350000000000 : Int) * 1 - (0 : Int) * 12022503430337116356721) * (12022503430337116356721 : Int) = (1287564213350000000000 : Int) * 12022503430337116356721 * 1 := rfl
  have hBridge16 : (q11EdgeS003G012082E0AtanReduced - ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1287564213350000000000) (12022503430337116356721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1287564213350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12022503430337116356721 * 1 := rfl
  have hBridge22 : (q11EdgeS003G012082E0AtanReduced * ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G012082E0AtanReduced * ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1287564213350000000000 : Int) * 1 * (12022503430337116356721 : Int) = (1287564213350000000000 : Int) * 12022503430337116356721 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082E0AtanReduced - ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082E0AtanReduced * ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1287564213350000000000) (12022503430337116356721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G012082E0AtanRatio = N3.frac (1287564213350000000000) (12022503430337116356721) := rfl
  have hInt35 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12022503430337116356721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1287564213350000000000 : Int) * 12022503430337116356721 = (1287564213350000000000 : Int) * 12022503430337116356721 := rfl
  have hBridge38 : ((q11EdgeS003G012082E0AtanReduced - ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G012082E0AtanReduced * ((q11EdgeS003G012082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G012082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G012082E0AtanDown_exact : rdn q11EdgeS003G012082E0AtanRatio = q11EdgeS003G012082E0AtanDown := by
  have hBridge1 : q11EdgeS003G012082E0AtanRatio = N3.frac (1287564213350000000000) (12022503430337116356721) := rfl
  have hInt2 : 0 < (12022503430337116356721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117753497205 : Int) * 12022503430337116356721 ≤ (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5278906890693943535195 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 < ((117753497205 : Int)+1) * 12022503430337116356721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6743596539643172821525 rfl
  have hBridge5 : (rdn q11EdgeS003G012082E0AtanRatio) = N3.frac (117753497205) 1099511627776 := root129_rdn_cert (117753497205 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117753497205 : Int) * 1099511627776 = (117753497205 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G012082E0AtanRatio) = q11EdgeS003G012082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G012082E0AtanUp_exact : rup q11EdgeS003G012082E0AtanRatio = q11EdgeS003G012082E0AtanUp := by
  have hBridge1 : q11EdgeS003G012082E0AtanRatio = N3.frac (1287564213350000000000) (12022503430337116356721) := rfl
  have hInt2 : 0 < (12022503430337116356721 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117753497206 : Int)-1) * 12022503430337116356721 < (1287564213350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5278906890693943535194 rfl
  have hInt4 : (1287564213350000000000 : Int) * 1099511627776 ≤ (117753497206 : Int) * 12022503430337116356721 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6743596539643172821526 rfl
  have hBridge5 : (rup q11EdgeS003G012082E0AtanRatio) = N3.frac (117753497206) 1099511627776 := root129_rup_cert (117753497206 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G012082E0AtanUp = N3.frac (58876748603) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117753497206 : Int) * 549755813888 = (58876748603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G012082E0AtanRatio) = q11EdgeS003G012082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G012082E0AtanH0 : Rat := ((198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977 : Rat) / (77 * 2 ^ 400))
def q11EdgeS003G012082E0AtanH1 : Rat := ((163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797 : Rat) / (231 * 2 ^ 320))
def q11EdgeS003G012082E0AtanH2 : Rat := ((134942497744564887129667205257050078210723960637111534563977430900953323877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G012082E0AtanH3 : Rat := ((15934448546369992981143458026530729805697289997911 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G012082E0AtanH4 : Rat := ((13173391040824849436459711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G012082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G012082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G012082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G012082E0AtanP1 : Rat := ((13865886104007942812025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G012082E0AtanP2 : Rat := ((192262797449320567069768326289462864484600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G012082E0AtanP3 : Rat := ((2665894051470227802433641236724602589157074997448034231271572515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G012082E0AtanP4 : Rat := ((36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G012082E0AtanP5 : Rat := ((512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G012082E0AtanP6 : Rat := ((7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G012082E0AtanH6_exact : hsum (-q11EdgeS003G012082E0AtanDown ^ 2) 6 0 = q11EdgeS003G012082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge8 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (-13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G012082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G012082E0AtanH5_exact : hsum (-q11EdgeS003G012082E0AtanDown ^ 2) 5 1 = q11EdgeS003G012082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge8 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (-13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13865886104007942812025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH6)) = q11EdgeS003G012082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E0AtanDown ^ 2) 5 0 q11EdgeS003G012082E0AtanH6 q11EdgeS003G012082E0AtanH5 q11EdgeS003G012082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9573a85f3966128a : q11EdgeS003G012082E0AtanH4 = N3.frac (13173391040824849436459711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanH4_exact : hsum (-q11EdgeS003G012082E0AtanDown ^ 2) 4 2 = q11EdgeS003G012082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge8 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (-13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E0AtanH4 = N3.frac (13173391040824849436459711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9573a85f3966128a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13865886104007942812025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13865886104007942812025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH5) = N3.frac (-13865886104007942812025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13865886104007942812025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13173391040824849436459711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH5)) = N3.frac (13173391040824849436459711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13173391040824849436459711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13173391040824849436459711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH5)) = q11EdgeS003G012082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E0AtanDown ^ 2) 4 1 q11EdgeS003G012082E0AtanH5 q11EdgeS003G012082E0AtanH4 q11EdgeS003G012082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7ae255354f5ff068 : q11EdgeS003G012082E0AtanH3 = N3.frac (15934448546369992981143458026530729805697289997911) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanH3_exact : hsum (-q11EdgeS003G012082E0AtanDown ^ 2) 3 3 = q11EdgeS003G012082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge8 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (-13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E0AtanH3 = N3.frac (15934448546369992981143458026530729805697289997911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ae255354f5ff068
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E0AtanH4 = N3.frac (13173391040824849436459711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9573a85f3966128a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13865886104007942812025 : Int) * (13173391040824849436459711 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20295637752848445585296447621197630073995424975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH4) = N3.frac (-20295637752848445585296447621197630073995424975) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20295637752848445585296447621197630073995424975 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15934448546369992981143458026530729805697289997911 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH4)) = N3.frac (15934448546369992981143458026530729805697289997911) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15934448546369992981143458026530729805697289997911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15934448546369992981143458026530729805697289997911 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH4)) = q11EdgeS003G012082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E0AtanDown ^ 2) 3 2 q11EdgeS003G012082E0AtanH4 q11EdgeS003G012082E0AtanH3 q11EdgeS003G012082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e6ceca4872f93c9d : q11EdgeS003G012082E0AtanH2 = N3.frac (134942497744564887129667205257050078210723960637111534563977430900953323877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanH2_exact : hsum (-q11EdgeS003G012082E0AtanDown ^ 2) 2 4 = q11EdgeS003G012082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge8 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (-13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E0AtanH2 = N3.frac (134942497744564887129667205257050078210723960637111534563977430900953323877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6ceca4872f93c9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E0AtanH3 = N3.frac (15934448546369992981143458026530729805697289997911) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7ae255354f5ff068
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13865886104007942812025 : Int) * (15934448546369992981143458026530729805697289997911 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-220945248674141249649340460030929501598459884462225042277249319715679775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH3) = N3.frac (-220945248674141249649340460030929501598459884462225042277249319715679775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-220945248674141249649340460030929501598459884462225042277249319715679775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134942497744564887129667205257050078210723960637111534563977430900953323877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH3)) = N3.frac (134942497744564887129667205257050078210723960637111534563977430900953323877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134942497744564887129667205257050078210723960637111534563977430900953323877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134942497744564887129667205257050078210723960637111534563977430900953323877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH3)) = q11EdgeS003G012082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E0AtanDown ^ 2) 2 3 q11EdgeS003G012082E0AtanH3 q11EdgeS003G012082E0AtanH2 q11EdgeS003G012082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ab5aa3af21057011 : q11EdgeS003G012082E0AtanH1 = N3.frac (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanH1_exact : hsum (-q11EdgeS003G012082E0AtanDown ^ 2) 1 5 = q11EdgeS003G012082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge8 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (-13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E0AtanH1 = N3.frac (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab5aa3af21057011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E0AtanH2 = N3.frac (134942497744564887129667205257050078210723960637111534563977430900953323877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6ceca4872f93c9d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13865886104007942812025 : Int) * (134942497744564887129667205257050078210723960637111534563977430900953323877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-374219460863297086574270002576426543181270878031041428513454886851429971393738880770570791044185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH2) = N3.frac (-374219460863297086574270002576426543181270878031041428513454886851429971393738880770570791044185) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-374219460863297086574270002576426543181270878031041428513454886851429971393738880770570791044185 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH2)) = N3.frac (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH2)) = q11EdgeS003G012082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E0AtanDown ^ 2) 1 4 q11EdgeS003G012082E0AtanH2 q11EdgeS003G012082E0AtanH1 q11EdgeS003G012082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_96472bf31ac5a328 : q11EdgeS003G012082E0AtanH0 = N3.frac (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanH0_exact : hsum (-q11EdgeS003G012082E0AtanDown ^ 2) 0 6 = q11EdgeS003G012082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge8 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (-13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G012082E0AtanH0 = N3.frac (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96472bf31ac5a328
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G012082E0AtanH1 = N3.frac (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ab5aa3af21057011
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13865886104007942812025 : Int) * (163348343383320185084693861367326233194864435587369139000381839141756628970928105709456368320983797 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-754989841543832381644884513392609062845615461107274315263689062528337552383134200390669290009891527876656542387547252975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH1) = N3.frac (-754989841543832381644884513392609062845615461107274315263689062528337552383134200390669290009891527876656542387547252975) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-754989841543832381644884513392609062845615461107274315263689062528337552383134200390669290009891527876656542387547252975 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH1)) = N3.frac (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G012082E0AtanDown ^ 2)) * q11EdgeS003G012082E0AtanH1)) = q11EdgeS003G012082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G012082E0AtanDown ^ 2) 0 5 q11EdgeS003G012082E0AtanH1 q11EdgeS003G012082E0AtanH0 q11EdgeS003G012082E0AtanH1_exact hBridge33
theorem q11EdgeS003G012082E0AtanP0_exact : (q11EdgeS003G012082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G012082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G012082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_291509522d1f2a85 : q11EdgeS003G012082E0AtanP1 = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanP1_exact : (q11EdgeS003G012082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G012082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G012082E0AtanP1 = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_291509522d1f2a85
  have hBridge2 : q11EdgeS003G012082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge10 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13865886104007942812025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0AtanP0 * (q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13865886104007942812025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13865886104007942812025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E0AtanP0 * (q11EdgeS003G012082E0AtanDown ^ 2)) = q11EdgeS003G012082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0AtanDown ^ 2) 0 q11EdgeS003G012082E0AtanP0 q11EdgeS003G012082E0AtanP1 q11EdgeS003G012082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dd16b1839b1b9c4c : q11EdgeS003G012082E0AtanP2 = N3.frac (192262797449320567069768326289462864484600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanP2_exact : (q11EdgeS003G012082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G012082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G012082E0AtanP2 = N3.frac (192262797449320567069768326289462864484600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd16b1839b1b9c4c
  have hBridge2 : q11EdgeS003G012082E0AtanP1 = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_291509522d1f2a85
  have hBridge3 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge10 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13865886104007942812025 : Int) * (13865886104007942812025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (192262797449320567069768326289462864484600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0AtanP1 * (q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (192262797449320567069768326289462864484600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192262797449320567069768326289462864484600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (192262797449320567069768326289462864484600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E0AtanP1 * (q11EdgeS003G012082E0AtanDown ^ 2)) = q11EdgeS003G012082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0AtanDown ^ 2) 1 q11EdgeS003G012082E0AtanP1 q11EdgeS003G012082E0AtanP2 q11EdgeS003G012082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_87e3633315b44209 : q11EdgeS003G012082E0AtanP3 = N3.frac (2665894051470227802433641236724602589157074997448034231271572515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanP3_exact : (q11EdgeS003G012082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G012082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G012082E0AtanP3 = N3.frac (2665894051470227802433641236724602589157074997448034231271572515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87e3633315b44209
  have hBridge2 : q11EdgeS003G012082E0AtanP2 = N3.frac (192262797449320567069768326289462864484600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dd16b1839b1b9c4c
  have hBridge3 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge10 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192262797449320567069768326289462864484600625 : Int) * (13865886104007942812025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2665894051470227802433641236724602589157074997448034231271572515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0AtanP2 * (q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (2665894051470227802433641236724602589157074997448034231271572515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2665894051470227802433641236724602589157074997448034231271572515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2665894051470227802433641236724602589157074997448034231271572515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E0AtanP2 * (q11EdgeS003G012082E0AtanDown ^ 2)) = q11EdgeS003G012082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0AtanDown ^ 2) 2 q11EdgeS003G012082E0AtanP2 q11EdgeS003G012082E0AtanP3 q11EdgeS003G012082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2af67f28c6c582e2 : q11EdgeS003G012082E0AtanP4 = N3.frac (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanP4_exact : (q11EdgeS003G012082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G012082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G012082E0AtanP4 = N3.frac (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2af67f28c6c582e2
  have hBridge2 : q11EdgeS003G012082E0AtanP3 = N3.frac (2665894051470227802433641236724602589157074997448034231271572515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_87e3633315b44209
  have hBridge3 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge10 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2665894051470227802433641236724602589157074997448034231271572515625 : Int) * (13865886104007942812025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0AtanP3 * (q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E0AtanP3 * (q11EdgeS003G012082E0AtanDown ^ 2)) = q11EdgeS003G012082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0AtanDown ^ 2) 3 q11EdgeS003G012082E0AtanP3 q11EdgeS003G012082E0AtanP4 q11EdgeS003G012082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5d43303848b0e83a : q11EdgeS003G012082E0AtanP5 = N3.frac (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanP5_exact : (q11EdgeS003G012082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G012082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G012082E0AtanP5 = N3.frac (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d43303848b0e83a
  have hBridge2 : q11EdgeS003G012082E0AtanP4 = N3.frac (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2af67f28c6c582e2
  have hBridge3 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge10 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36964983283038467150808477100739700765795099325459036259408376685237765852217765750390625 : Int) * (13865886104007942812025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0AtanP4 * (q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E0AtanP4 * (q11EdgeS003G012082E0AtanDown ^ 2)) = q11EdgeS003G012082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0AtanDown ^ 2) 4 q11EdgeS003G012082E0AtanP4 q11EdgeS003G012082E0AtanP5 q11EdgeS003G012082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06f3d4cfa8bf4a5f : q11EdgeS003G012082E0AtanP6 = N3.frac (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanP6_exact : (q11EdgeS003G012082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G012082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G012082E0AtanP6 = N3.frac (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06f3d4cfa8bf4a5f
  have hBridge2 : q11EdgeS003G012082E0AtanP5 = N3.frac (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5d43303848b0e83a
  have hBridge3 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117753497205 : Int) * (117753497205 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13865886104007942812025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G012082E0AtanDown ^ 2) = (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanDown) := pow_two q11EdgeS003G012082E0AtanDown
  have hBridge10 : (q11EdgeS003G012082E0AtanDown ^ 2) = N3.frac (13865886104007942812025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (512552248039168986477580176911971834029944118679819683314171074962882059339993271866863629402095835804697265625 : Int) * (13865886104007942812025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G012082E0AtanP5 * (q11EdgeS003G012082E0AtanDown ^ 2)) = N3.frac (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G012082E0AtanP5 * (q11EdgeS003G012082E0AtanDown ^ 2)) = q11EdgeS003G012082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G012082E0AtanDown ^ 2) 5 q11EdgeS003G012082E0AtanP5 q11EdgeS003G012082E0AtanP6 q11EdgeS003G012082E0AtanP5_exact hBridge19
def q11EdgeS003G012082E0AtanSeries : QI := ⟨((366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Rat) / (1001 * 2 ^ 520)), ((366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G012082E0AtanShifted : QI := ⟨((366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Rat) / (1001 * 2 ^ 520)), ((366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS003G012082E0AtanPositive : QI := ⟨((479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423 : Rat) / (95462799072265625 * 2 ^ 520)), ((479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G012082E0AtanValue : QI := ⟨((804901225431 : Rat) / 549755813888), ((100612653179 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_fcd5fc12487fcf0d : q11EdgeS003G012082E0AtanSeries.lo = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7623f1ed4c0f8190 : q11EdgeS003G012082E0AtanSeries.hi = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanSeries_exact : atser q11EdgeS003G012082E0AtanRatio = q11EdgeS003G012082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G012082E0AtanRatio q11EdgeS003G012082E0AtanDown q11EdgeS003G012082E0AtanUp q11EdgeS003G012082E0AtanH0 q11EdgeS003G012082E0AtanP6 q11EdgeS003G012082E0AtanSeries
    q11EdgeS003G012082E0AtanDown_exact q11EdgeS003G012082E0AtanUp_exact q11EdgeS003G012082E0AtanH0_exact q11EdgeS003G012082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E0AtanDown = N3.frac (117753497205) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G012082E0AtanUp = N3.frac (58876748603) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G012082E0AtanH0 = N3.frac (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96472bf31ac5a328
  have hBridge7 : q11EdgeS003G012082E0AtanP6 = N3.frac (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06f3d4cfa8bf4a5f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (117753497205 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117753497205 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G012082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (117753497205 : Int) * (198078250771148129021860891730839305260541730586742936172697081391101529342913637786092022912560721492687887699514009736977 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (23324406748551680305416675898326193744301342469431897344665179170898731447352006533600969407907014877682006612162076825421463954649285 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanH0) = N3.frac (23324406748551680305416675898326193744301342469431897344665179170898731447352006533600969407907014877682006612162076825421463954649285) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (117753497205 : Int) * (7106991093664345603466409176686373070937274512348832916447573473512028152260438475881820999112729696795267583721316349992890869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (836873055883764413225935851298325182570199621020186034811921341542230748561080856501824468929331123831502038876955128317808676729220606689453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanP6) = N3.frac (836873055883764413225935851298325182570199621020186034811921341542230748561080856501824468929331123831502038876955128317808676729220606689453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (836873055883764413225935851298325182570199621020186034811921341542230748561080856501824468929331123831502038876955128317808676729220606689453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (836873055883764413225935851298325182570199621020186034811921341542230748561080856501824468929331123831502038876955128317808676729220606689453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanP6) / (13 : Rat)) = N3.frac (836873055883764413225935851298325182570199621020186034811921341542230748561080856501824468929331123831502038876955128317808676729220606689453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((23324406748551680305416675898326193744301342469431897344665179170898731447352006533600969407907014877682006612162076825421463954649285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (836873055883764413225935851298325182570199621020186034811921341542230748561080856501824468929331123831502038876955128317808676729220606689453125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanH0) - ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanP6) / (13 : Rat))) = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((23324406748551680305416675898326193744301342469431897344665179170898731447352006533600969407907014877682006612162076825421463954649285 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (836873055883764413225935851298325182570199621020186034811921341542230748561080856501824468929331123831502038876955128317808676729220606689453125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (366567208091796203841834631358600763699252490915008505672920453194839481352253796479879762654588999265610944487520038447319745205959769346784530962142133184705 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanH0) + ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanP6) / (13 : Rat))) = N3.frac (366567208091796203841834631358600763699252490915008505672920453194839481352253796479879762654588999265610944487520038447319745205959769346784530962142133184705) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((58876748603 : Int) * 1099511627776 - (117753497205 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G012082E0AtanUp - q11EdgeS003G012082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((366567208091796203841834631358600763699252490915008505672920453194839481352253796479879762654588999265610944487520038447319745205959769346784530962142133184705 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanH0) + ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G012082E0AtanUp - q11EdgeS003G012082E0AtanDown)) = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G012082E0AtanSeries.lo = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcd5fc12487fcf0d
  have hBridge52 : q11EdgeS003G012082E0AtanSeries.hi = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7623f1ed4c0f8190
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanH0) - ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanP6) / (13 : Rat))) = q11EdgeS003G012082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanH0) + ((q11EdgeS003G012082E0AtanDown * q11EdgeS003G012082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G012082E0AtanUp - q11EdgeS003G012082E0AtanDown)) = q11EdgeS003G012082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a6a11b083f029c94 : q11EdgeS003G012082E0AtanShifted.lo = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c33724a38e07dd91 : q11EdgeS003G012082E0AtanShifted.hi = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanShifted_exact : atanS q11EdgeS003G012082E0AtanReduced = q11EdgeS003G012082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G012082E0AtanReduced q11EdgeS003G012082E0AtanRatio q11EdgeS003G012082E0AtanIndex q11EdgeS003G012082E0AtanSeries q11EdgeS003G012082E0AtanShifted
    q11EdgeS003G012082E0AtanIndex_exact q11EdgeS003G012082E0AtanRatio_exact q11EdgeS003G012082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E0AtanSeries.lo = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fcd5fc12487fcf0d
  have hBridge5 : q11EdgeS003G012082E0AtanSeries.hi = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7623f1ed4c0f8190
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G012082E0AtanSeries.lo) = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G012082E0AtanSeries.hi) = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G012082E0AtanShifted.lo = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6a11b083f029c94
  have hBridge17 : q11EdgeS003G012082E0AtanShifted.hi = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c33724a38e07dd91
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G012082E0AtanSeries.lo) = q11EdgeS003G012082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G012082E0AtanSeries.hi) = q11EdgeS003G012082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G012082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2ce25a3f7c9491bd : q11EdgeS003G012082E0AtanPositive.lo = N3.frac (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a6334459b992ffe : q11EdgeS003G012082E0AtanPositive.hi = N3.frac (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G012082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G012082E0AtanPositive_exact : atanP q11EdgeS003G012082E0AtanMagnitude = q11EdgeS003G012082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G012082E0AtanMagnitude q11EdgeS003G012082E0AtanReduced q11EdgeS003G012082E0AtanShifted q11EdgeS003G012082E0AtanPositive
    q11EdgeS003G012082E0AtanReduced_exact q11EdgeS003G012082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E0AtanMagnitude = N3.frac (12022503430337116356721) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (1 : Int) * 1287564213350000000000 < (12022503430337116356721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10734939216987116356720 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G012082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G012082E0AtanShifted.lo = N3.frac (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6a11b083f029c94
  have hBridge24 : q11EdgeS003G012082E0AtanShifted.hi = N3.frac (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c33724a38e07dd91
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (366567208094921074140700939582213742526275450387062852413728089316849497468838793590438348040329425674777499950651025205372273235478112770439498535733729650881 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423 : Int) * 100000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082E0AtanShifted.hi) = N3.frac (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) - (366567208091667325391228531638963969578152548836892694931283344545478445465656292944601356202687718297395827494449987133332694116198826810568230988711957403455 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361 : Int) * 200000000000000000000 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082E0AtanShifted.lo) = N3.frac (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G012082E0AtanPositive.lo = N3.frac (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ce25a3f7c9491bd
  have hBridge46 : q11EdgeS003G012082E0AtanPositive.hi = N3.frac (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a6334459b992ffe
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G012082E0AtanShifted.hi) = q11EdgeS003G012082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G012082E0AtanShifted.lo) = q11EdgeS003G012082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G012082E0AtanValue_exact : atanI q11EdgeS003G012082E0AtanArgument = q11EdgeS003G012082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G012082E0AtanArgument q11EdgeS003G012082E0AtanMagnitude q11EdgeS003G012082E0AtanPositive q11EdgeS003G012082E0AtanValue
    q11EdgeS003G012082E0AtanMagnitude_exact q11EdgeS003G012082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E0AtanArgument = N3.frac (12022503430337116356721) (1287564213350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1287564213350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1287564213349999999999 rfl
  have hInt7 : (0 : Int) * 1287564213350000000000 ≤ (12022503430337116356721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12022503430337116356721 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G012082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G012082E0AtanPositive.lo = N3.frac (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ce25a3f7c9491bd
  have hBridge10 : q11EdgeS003G012082E0AtanPositive.hi = N3.frac (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a6334459b992ffe
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1609802450862 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28169462607924469328457413476483053439639577180723360605796233707393141548761717778360415178988485279376547722315256786571854007372068818750509638521092088901416527748661248 rfl
  have hInt13 : (479738604139435009325031308572824821705394266246365462123064737087827120176031391333023686388521717154947808365707295585211124002038161684812365667458563067992196468629937423 : Int) * 1099511627776 < ((1609802450862 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 299496937242479331859862875175959621697246291628187424821481232239029851471346205165454921062834520851427209358853506321450793372871059025887675973175445511098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS003G012082E0AtanPositive.lo) = N3.frac (1609802450862) 1099511627776 := root129_rdn_cert (1609802450862 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1609802450864 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41683349431563714625340348386471958367343149894437370685123410183422059523350517450107917707445827607916659586672197753950628500258954641322427234000101567319828135344603135 rfl
  have hInt17 : (479738604139745310988110719515639326687376030877624554836293106477359178299638277763043905586185438396690741444182897553582540393271268947148063349075447599830324225301701361 : Int) * 1099511627776 ≤ (1609802450864 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285983050418840086562979940265970716769542718914473414742154055763000933496757405493707418534377178522887097494496565354072018879984173203315758377696436032680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS003G012082E0AtanPositive.hi) = N3.frac (1609802450864) 1099511627776 := root129_rup_cert (1609802450864 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G012082E0AtanValue.lo = N3.frac (804901225431) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G012082E0AtanValue.hi = N3.frac (100612653179) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609802450862 : Int) * 549755813888 = (804901225431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G012082E0AtanPositive.lo) = q11EdgeS003G012082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609802450864 : Int) * 68719476736 = (100612653179 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G012082E0AtanPositive.hi) = q11EdgeS003G012082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G012082E0 : EV := ⟨⟨((71218274891 : Rat) / 1099511627776), ((71218275339 : Rat) / 1099511627776)⟩, ⟨((957101205229 : Rat) / 1099511627776), ((957101205417 : Rat) / 1099511627776)⟩, ⟨((804901225431 : Rat) / 549755813888), ((100612653179 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G012082E0AtU_exact : edge q11EdgeS003G012082E0U q11EdgeS003G012082Y = q11EdgeS003G012082E0 := by
  refine q11Edge082_exact q11EdgeS003G012082E0U q11EdgeS003G012082Y q11EdgeS003G012082E0LogArgument q11EdgeS003G012082E0AtanArgument q11EdgeS003G012082E0LogValue q11EdgeS003G012082E0AtanValue q11EdgeS003G012082E0
    q11EdgeS003G012082E0LogArgument_exact q11EdgeS003G012082E0AtanArgument_exact q11EdgeS003G012082E0LogValue_exact q11EdgeS003G012082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G012082E0U = N3.frac (12022503430337116356721) (5063226162868732645000) := rfl
  have hBridge5 : q11EdgeS003G012082Y = N3.frac (257512842670000000) (1012645232573746529) := rfl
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
  have hInt17 : 0 < (5063226162868732645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5063226162868732644999 rfl
  have hInt18 : (0 : Int) * 5063226162868732645000 ≤ (12022503430337116356721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12022503430337116356721 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G012082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1012645232573746529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1012645232573746528 rfl
  have hInt22 : (0 : Int) * 1012645232573746529 ≤ (257512842670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 257512842670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G012082E0LogValue.lo = N3.frac (957101205229) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G012082E0LogValue.hi = N3.frac (957101205417) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (957101205229 : Int) * (1099511627776 : Int) = (957101205229 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.lo) = N3.frac (957101205229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (957101205417 : Int) * (1099511627776 : Int) = (957101205417 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.hi) = N3.frac (957101205417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G012082E0AtanValue.lo = N3.frac (804901225431) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G012082E0AtanValue.hi = N3.frac (100612653179) (68719476736) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((957101205229 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142410422547 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.lo) - (1 : Rat)) = N3.frac (-142410422547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12022503430337116356721 : Int) * (-142410422547 : Int) * (5567076040133830720318099947520000 : Int) = (-1712129793587065719018142793388387 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1712129793587065719018142793388387) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (257512842670000000 : Int) * (804901225431 : Int) * (4349278156354555250248515584 : Int) = (1619315645541432077662265625 : Int) * 1012645232573746529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.lo) = N3.frac (1619315645541432077662265625) (4349278156354555250248515584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4349278156354555250248515584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1712129793587065719018142793388387 : Int) * 4349278156354555250248515584 + (1619315645541432077662265625 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (360594232705967340389557206611613 : Int) * 5567076040133830720318099947520000 * 4349278156354555250248515584 := rfl
  have hBridge57 : ((q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.lo)) = N3.frac (360594232705967340389557206611613) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((957101205417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-142410422359 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.hi) - (1 : Rat)) = N3.frac (-142410422359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5063226162868732645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12022503430337116356721 : Int) * (-142410422359 : Int) * (5567076040133830720318099947520000 : Int) = (-1712129791326835074114764918324839 : Int) * 5063226162868732645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1712129791326835074114764918324839) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1012645232573746529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543659769544319406281064448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (257512842670000000 : Int) * (100612653179 : Int) * (543659769544319406281064448 : Int) = (202414455692930487093203125 : Int) * 1012645232573746529 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.hi) = N3.frac (202414455692930487093203125) (543659769544319406281064448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543659769544319406281064448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5567076040133830720318099947520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1712129791326835074114764918324839 : Int) * 543659769544319406281064448 + (202414455692930487093203125 : Int) * 5567076040133830720318099947520000) * (5567076040133830720318099947520000 : Int) = (360594234968773113719635081675161 : Int) * 5567076040133830720318099947520000 * 543659769544319406281064448 := rfl
  have hBridge77 : ((q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.hi)) = N3.frac (360594234968773113719635081675161) (5567076040133830720318099947520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (71218274891 : Int) * 5567076040133830720318099947520000 ≤ (360594232705967340389557206611613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3824982951940533168114125334642688 rfl
  have hInt80 : (360594232705967340389557206611613 : Int) * 1099511627776 < ((71218274891 : Int)+1) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1742093088193297552203974612877311 rfl
  have hBridge81 : (rdn ((q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.lo))) = N3.frac (71218274891) 1099511627776 := root129_rdn_cert (71218274891 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5567076040133830720318099947520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((71218275339 : Int)-1) * 5567076040133830720318099947520000 < (360594234968773113719635081675161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3323252187202613737888269715111935 rfl
  have hInt84 : (360594234968773113719635081675161 : Int) * 1099511627776 ≤ (71218275339 : Int) * 5567076040133830720318099947520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2243823852931216982429830232408064 rfl
  have hBridge85 : (rup ((q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.hi))) = N3.frac (71218275339) 1099511627776 := root129_rup_cert (71218275339 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G012082E0.g.lo = N3.frac (71218274891) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (71218274891 : Int) * 1099511627776 = (71218274891 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.lo))) = q11EdgeS003G012082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G012082E0.g.hi = N3.frac (71218275339) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (71218275339 : Int) * 1099511627776 = (71218275339 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G012082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G012082Y * q11EdgeS003G012082E0AtanValue.hi))) = q11EdgeS003G012082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G012082E0.l.lo = N3.frac (957101205229) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (957101205229 : Int) * 1099511627776 = (957101205229 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.lo) = q11EdgeS003G012082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G012082E0.l.hi = N3.frac (957101205417) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (957101205417 : Int) * 1099511627776 = (957101205417 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G012082E0LogValue.hi) = q11EdgeS003G012082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G012082E0.a.lo = N3.frac (804901225431) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (804901225431 : Int) * 549755813888 = (804901225431 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G012082E0AtanValue.lo = q11EdgeS003G012082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G012082E0.a.hi = N3.frac (100612653179) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (100612653179 : Int) * 68719476736 = (100612653179 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G012082E0AtanValue.hi = q11EdgeS003G012082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G012082E0_exact : edge (q11EdgeS003G012082X) q11EdgeS003G012082Y = q11EdgeS003G012082E0 := by
  rw [q11EdgeS003G012082E0U_exact]
  exact q11EdgeS003G012082E0AtU_exact

end Li2Lean.P0.Q11Data
end
