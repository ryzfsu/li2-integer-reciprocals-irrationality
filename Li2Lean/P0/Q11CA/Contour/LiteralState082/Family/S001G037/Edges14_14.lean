/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082E0U : Rat := ((187958440810476208961 : Rat) / 78401692340371445000)
def q11EdgeS001G037082E0LogArgument : Rat := ((35441735026760123969070409471794536699521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082E0AtanArgument : Rat := ((187958440810476208961 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082E0U_exact : q11EdgeS001G037082X = q11EdgeS001G037082E0U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082E0U = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187958440810476208961 : Int) * 78401692340371445000 = (187958440810476208961 : Int) * 78401692340371445000 := rfl
  have hBridge6 : q11EdgeS001G037082X = q11EdgeS001G037082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G037082E0LogArgument_exact : q11EdgeS001G037082E0U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082E0LogArgument := by
  have hBridge1 : q11EdgeS001G037082E0U = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (187958440810476208961 : Int) * (187958440810476208961 : Int) * (6146825361834258508822600571388025000000 : Int) = (35328375471905288443718846971794536699521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082E0U * q11EdgeS001G037082E0U) = N3.frac (35328375471905288443718846971794536699521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0U ^ 2) = (q11EdgeS001G037082E0U * q11EdgeS001G037082E0U) := pow_two q11EdgeS001G037082E0U
  have hBridge8 : (q11EdgeS001G037082E0U ^ 2) = N3.frac (35328375471905288443718846971794536699521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((35328375471905288443718846971794536699521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (35441735026760123969070409471794536699521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082E0U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (35441735026760123969070409471794536699521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082E0LogArgument = N3.frac (35441735026760123969070409471794536699521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (35441735026760123969070409471794536699521 : Int) * 6146825361834258508822600571388025000000 = (35441735026760123969070409471794536699521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082E0U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082E0AtanArgument_exact : q11EdgeS001G037082E0U / q11EdgeS001G037082Y = q11EdgeS001G037082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G037082E0U = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (187958440810476208961 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (187958440810476208961 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082E0U / q11EdgeS001G037082Y) = N3.frac (187958440810476208961) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082E0AtanArgument = N3.frac (187958440810476208961) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (187958440810476208961 : Int) * 10647044418750000000 = (187958440810476208961 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082E0U / q11EdgeS001G037082Y) = q11EdgeS001G037082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082E0LogK : Int := 3
def q11EdgeS001G037082E0LogDown : Rat := ((792453776473 : Rat) / 1099511627776)
def q11EdgeS001G037082E0LogUp : Rat := ((396226888237 : Rat) / 549755813888)
def q11EdgeS001G037082E0LogY : Rat := ((-307057851303 : Rat) / 1891965404249)
theorem q11EdgeS001G037082E0LogK_exact : logRed q11EdgeS001G037082E0LogArgument = q11EdgeS001G037082E0LogK := by
  have hBridge1 : q11EdgeS001G037082E0LogArgument = N3.frac (35441735026760123969070409471794536699521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2503296748716444329203297134209707917119 : Int) * 35441735026760123969070409471794536699521 + (14433658813902479229059473171916776977507 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082E0LogArgument.num = (35441735026760123969070409471794536699521 : Int) ∧ q11EdgeS001G037082E0LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (-2503296748716444329203297134209707917119) (14433658813902479229059473171916776977507) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 35441735026760123969070409471794536699521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (35441735026760123969070409471794536699521 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 35441735026760123969070409471794536699521 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24587301447337034035290402285552100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (35441735026760123969070409471794536699521 : Int) * 1 * (24587301447337034035290402285552100000000 : Int) = (35441735026760123969070409471794536699521 : Int) * 6146825361834258508822600571388025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082E0LogArgument / pow2z (2 : Int)) = N3.frac (35441735026760123969070409471794536699521) (24587301447337034035290402285552100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24587301447337034035290402285552100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24587301447337034035290402285552099999999 rfl
  have hInt41 : (4 : Int) * 24587301447337034035290402285552100000000 < (35441735026760123969070409471794536699521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7975999290932235766049619273175210098562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G037082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 35441735026760123969070409471794536699521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G037082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G037082E0LogDown_exact : rdn (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK) = q11EdgeS001G037082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogArgument = N3.frac (35441735026760123969070409471794536699521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49174602894674068070580804571104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35441735026760123969070409471794536699521 : Int) * 1 * (49174602894674068070580804571104200000000 : Int) = (35441735026760123969070409471794536699521 : Int) * 6146825361834258508822600571388025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK) = N3.frac (35441735026760123969070409471794536699521) (49174602894674068070580804571104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49174602894674068070580804571104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792453776473 : Int) * 49174602894674068070580804571104200000000 ≤ (35441735026760123969070409471794536699521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34116123726532503013355064722618709495296 rfl
  have hInt18 : (35441735026760123969070409471794536699521 : Int) * 1099511627776 < ((792453776473 : Int)+1) * 49174602894674068070580804571104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15058479168141565057225739848485490504703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK)) = N3.frac (792453776473) 1099511627776 := root129_rdn_cert (792453776473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082E0LogDown = N3.frac (792453776473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792453776473 : Int) * 1099511627776 = (792453776473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK)) = q11EdgeS001G037082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082E0LogUp_exact : rup (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK) = q11EdgeS001G037082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G037082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G037082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogArgument = N3.frac (35441735026760123969070409471794536699521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49174602894674068070580804571104200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35441735026760123969070409471794536699521 : Int) * 1 * (49174602894674068070580804571104200000000 : Int) = (35441735026760123969070409471794536699521 : Int) * 6146825361834258508822600571388025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK) = N3.frac (35441735026760123969070409471794536699521) (49174602894674068070580804571104200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49174602894674068070580804571104200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792453776474 : Int)-1) * 49174602894674068070580804571104200000000 < (35441735026760123969070409471794536699521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34116123726532503013355064722618709495295 rfl
  have hInt18 : (35441735026760123969070409471794536699521 : Int) * 1099511627776 ≤ (792453776474 : Int) * 49174602894674068070580804571104200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15058479168141565057225739848485490504704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK)) = N3.frac (792453776474) 1099511627776 := root129_rup_cert (792453776474 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082E0LogUp = N3.frac (396226888237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792453776474 : Int) * 549755813888 = (396226888237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082E0LogArgument / pow2z q11EdgeS001G037082E0LogK)) = q11EdgeS001G037082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082E0LogY_exact : logCoordinate q11EdgeS001G037082E0LogDown = q11EdgeS001G037082E0LogY := by
  have hBridge1 : q11EdgeS001G037082E0LogDown = N3.frac (792453776473) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792453776473 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-307057851303 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082E0LogDown - (1 : Rat)) = N3.frac (-307057851303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792453776473 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1891965404249 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082E0LogDown + (1 : Rat)) = N3.frac (1891965404249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-307057851303 : Int) * 1099511627776 * (1891965404249 : Int) = (-307057851303 : Int) * 1099511627776 * (1891965404249 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082E0LogDown - (1 : Rat)) / (q11EdgeS001G037082E0LogDown + (1 : Rat))) = N3.frac (-307057851303) (1891965404249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082E0LogDown = ((q11EdgeS001G037082E0LogDown - (1 : Rat)) / (q11EdgeS001G037082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082E0LogDown = N3.frac (-307057851303) (1891965404249) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt23 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-307057851303 : Int) * 1891965404249 = (-307057851303 : Int) * 1891965404249 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082E0LogDown = q11EdgeS001G037082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082E0LogH0 : Rat := ((32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436 : Rat) / 32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055)
def q11EdgeS001G037082E0LogH1 : Rat := ((9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727 : Rat) / 27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165)
def q11EdgeS001G037082E0LogH2 : Rat := ((514203034200102455764435399338751553747809847065663478729752362970369163936 : Rat) / 2522561913241522923805665933282024859155792363276838469859398903033036910055)
def q11EdgeS001G037082E0LogH3 : Rat := ((143893309211388890234189156981998548876896738752855 : Rat) / 986605400447568282954117014716599550784085769116077)
def q11EdgeS001G037082E0LogH4 : Rat := ((40223424716047239188974292 : Rat) / 354373775996633116738146099)
def q11EdgeS001G037082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082E0LogP1 : Rat := ((94284524046815258797809 : Rat) / 3579533090875081987254001)
def q11EdgeS001G037082E0LogP2 : Rat := ((8889571474734484785568136072137832975943200481 : Rat) / 12813057148669717960443078113202591568624490508001)
def q11EdgeS001G037082E0LogP3 : Rat := ((838149015475486513583849294548636783613876442293557156568007930546129 : Rat) / 45864762058936780432830289696036815621014406605033426724716343691509762001)
def q11EdgeS001G037082E0LogP4 : Rat := ((79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361 : Rat) / 164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001)
def q11EdgeS001G037082E0LogP5 : Rat := ((7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049 : Rat) / 587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001)
def q11EdgeS001G037082E0LogP6 : Rat := ((702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641 : Rat) / 2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001)
theorem q11EdgeS001G037082E0LogH6_exact : hsum (q11EdgeS001G037082E0LogY ^ 2) 6 0 = q11EdgeS001G037082E0LogH6 := by
  have hBridge1 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt2 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge6 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge8 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082E0LogH5_exact : hsum (q11EdgeS001G037082E0LogY ^ 2) 5 1 = q11EdgeS001G037082E0LogH5 := by
  have hBridge1 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt2 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge6 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge8 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94284524046815258797809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3579533090875081987254001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH6)) = q11EdgeS001G037082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 5 0 q11EdgeS001G037082E0LogH6 q11EdgeS001G037082E0LogH5 q11EdgeS001G037082E0LogH6_exact hBridge32
theorem q11EdgeS001G037082E0LogH4_exact : hsum (q11EdgeS001G037082E0LogY ^ 2) 4 2 = q11EdgeS001G037082E0LogH4 := by
  have hBridge1 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt2 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge6 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge8 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogH4 = N3.frac (40223424716047239188974292) (354373775996633116738146099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39374863999625901859794011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94284524046815258797809 : Int) * (1 : Int) * (39374863999625901859794011 : Int) = (94284524046815258797809 : Int) * 3579533090875081987254001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH5) = N3.frac (94284524046815258797809) (39374863999625901859794011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39374863999625901859794011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354373775996633116738146099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39374863999625901859794011 + (94284524046815258797809 : Int) * 9) * (354373775996633116738146099 : Int) = (40223424716047239188974292 : Int) * 9 * 39374863999625901859794011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH5)) = N3.frac (40223424716047239188974292) (354373775996633116738146099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354373775996633116738146099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354373775996633116738146099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40223424716047239188974292 : Int) * 354373775996633116738146099 = (40223424716047239188974292 : Int) * 354373775996633116738146099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH5)) = q11EdgeS001G037082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 4 1 q11EdgeS001G037082E0LogH5 q11EdgeS001G037082E0LogH4 q11EdgeS001G037082E0LogH5_exact hBridge32
theorem q11EdgeS001G037082E0LogH3_exact : hsum (q11EdgeS001G037082E0LogY ^ 2) 3 3 = q11EdgeS001G037082E0LogH3 := by
  have hBridge1 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt2 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge6 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge8 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogH3 = N3.frac (143893309211388890234189156981998548876896738752855) (986605400447568282954117014716599550784085769116077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E0LogH4 = N3.frac (40223424716047239188974292) (354373775996633116738146099) := rfl
  have hInt19 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354373775996633116738146099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140943628635366897564873859245228507254869395588011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94284524046815258797809 : Int) * (40223424716047239188974292 : Int) * (140943628635366897564873859245228507254869395588011 : Int) = (421382939431713238473613962395720231718191880692 : Int) * 3579533090875081987254001 * 354373775996633116738146099 := rfl
  have hBridge23 : ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH4) = N3.frac (421382939431713238473613962395720231718191880692) (140943628635366897564873859245228507254869395588011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140943628635366897564873859245228507254869395588011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (986605400447568282954117014716599550784085769116077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140943628635366897564873859245228507254869395588011 + (421382939431713238473613962395720231718191880692 : Int) * 7) * (986605400447568282954117014716599550784085769116077 : Int) = (143893309211388890234189156981998548876896738752855 : Int) * 7 * 140943628635366897564873859245228507254869395588011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH4)) = N3.frac (143893309211388890234189156981998548876896738752855) (986605400447568282954117014716599550784085769116077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (986605400447568282954117014716599550784085769116077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (986605400447568282954117014716599550784085769116077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143893309211388890234189156981998548876896738752855 : Int) * 986605400447568282954117014716599550784085769116077 = (143893309211388890234189156981998548876896738752855 : Int) * 986605400447568282954117014716599550784085769116077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH4)) = q11EdgeS001G037082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 3 2 q11EdgeS001G037082E0LogH4 q11EdgeS001G037082E0LogH3 q11EdgeS001G037082E0LogH4_exact hBridge32
theorem q11EdgeS001G037082E0LogH2_exact : hsum (q11EdgeS001G037082E0LogY ^ 2) 2 4 = q11EdgeS001G037082E0LogH2 := by
  have hBridge1 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt2 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge6 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge8 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogH2 = N3.frac (514203034200102455764435399338751553747809847065663478729752362970369163936) (2522561913241522923805665933282024859155792363276838469859398903033036910055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E0LogH3 = N3.frac (143893309211388890234189156981998548876896738752855) (986605400447568282954117014716599550784085769116077) := rfl
  have hInt19 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (986605400447568282954117014716599550784085769116077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504512382648304584761133186656404971831158472655367693971879780606607382011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94284524046815258797809 : Int) * (143893309211388890234189156981998548876896738752855 : Int) * (504512382648304584761133186656404971831158472655367693971879780606607382011 : Int) = (1938130310359574200660442536469316383330274882059156951574516472752356385 : Int) * 3579533090875081987254001 * 986605400447568282954117014716599550784085769116077 := rfl
  have hBridge23 : ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH3) = N3.frac (1938130310359574200660442536469316383330274882059156951574516472752356385) (504512382648304584761133186656404971831158472655367693971879780606607382011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504512382648304584761133186656404971831158472655367693971879780606607382011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2522561913241522923805665933282024859155792363276838469859398903033036910055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504512382648304584761133186656404971831158472655367693971879780606607382011 + (1938130310359574200660442536469316383330274882059156951574516472752356385 : Int) * 5) * (2522561913241522923805665933282024859155792363276838469859398903033036910055 : Int) = (514203034200102455764435399338751553747809847065663478729752362970369163936 : Int) * 5 * 504512382648304584761133186656404971831158472655367693971879780606607382011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH3)) = N3.frac (514203034200102455764435399338751553747809847065663478729752362970369163936) (2522561913241522923805665933282024859155792363276838469859398903033036910055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2522561913241522923805665933282024859155792363276838469859398903033036910055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2522561913241522923805665933282024859155792363276838469859398903033036910055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (514203034200102455764435399338751553747809847065663478729752362970369163936 : Int) * 2522561913241522923805665933282024859155792363276838469859398903033036910055 = (514203034200102455764435399338751553747809847065663478729752362970369163936 : Int) * 2522561913241522923805665933282024859155792363276838469859398903033036910055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH3)) = q11EdgeS001G037082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 2 3 q11EdgeS001G037082E0LogH3 q11EdgeS001G037082E0LogH2 q11EdgeS001G037082E0LogH3_exact hBridge32
theorem q11EdgeS001G037082E0LogH1_exact : hsum (q11EdgeS001G037082E0LogY ^ 2) 1 5 = q11EdgeS001G037082E0LogH1 := by
  have hBridge1 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt2 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge6 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge8 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogH1 = N3.frac (9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727) (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E0LogH2 = N3.frac (514203034200102455764435399338751553747809847065663478729752362970369163936) (2522561913241522923805665933282024859155792363276838469859398903033036910055) := rfl
  have hInt19 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2522561913241522923805665933282024859155792363276838469859398903033036910055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9029593842229188959766576677263912096474954927371757653512838076263739633607753666614564087475880055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94284524046815258797809 : Int) * (514203034200102455764435399338751553747809847065663478729752362970369163936 : Int) * (9029593842229188959766576677263912096474954927371757653512838076263739633607753666614564087475880055 : Int) = (48481388342984928913677276360599275574717792370753501105524831156057266176456208177935387798616224 : Int) * 3579533090875081987254001 * 2522561913241522923805665933282024859155792363276838469859398903033036910055 := rfl
  have hBridge23 : ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH2) = N3.frac (48481388342984928913677276360599275574717792370753501105524831156057266176456208177935387798616224) (9029593842229188959766576677263912096474954927371757653512838076263739633607753666614564087475880055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9029593842229188959766576677263912096474954927371757653512838076263739633607753666614564087475880055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9029593842229188959766576677263912096474954927371757653512838076263739633607753666614564087475880055 + (48481388342984928913677276360599275574717792370753501105524831156057266176456208177935387798616224 : Int) * 3) * (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 : Int) = (9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727 : Int) * 3 * 9029593842229188959766576677263912096474954927371757653512838076263739633607753666614564087475880055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH2)) = N3.frac (9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727) (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727 : Int) * 27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 = (9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727 : Int) * 27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH2)) = q11EdgeS001G037082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 1 4 q11EdgeS001G037082E0LogH2 q11EdgeS001G037082E0LogH1 q11EdgeS001G037082E0LogH2_exact hBridge32
theorem q11EdgeS001G037082E0LogH0_exact : hsum (q11EdgeS001G037082E0LogY ^ 2) 0 6 = q11EdgeS001G037082E0LogH0 := by
  have hBridge1 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt2 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge6 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge8 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082E0LogH0 = N3.frac (32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436) (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082E0LogH1 = N3.frac (9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727) (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165) := rfl
  have hInt19 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94284524046815258797809 : Int) * (9175038007258143746507608506345709923199108304484018156829412569731911432137122291148370250871728727 : Int) * (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) = (288354697208591469017523433341869644998654055266537882095312592505844510037188705108202967226249665211731924912746529986381 : Int) * 3579533090875081987254001 * 27088781526687566879299730031791736289424864782115272960538514228791218900823260999843692262427640165 := rfl
  have hBridge23 : ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH1) = N3.frac (288354697208591469017523433341869644998654055266537882095312592505844510037188705108202967226249665211731924912746529986381) (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 + (288354697208591469017523433341869644998654055266537882095312592505844510037188705108202967226249665211731924912746529986381 : Int) * 1) * (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) = (32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436 : Int) * 1 * 32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH1)) = N3.frac (32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436) (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436 : Int) * 32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 = (32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436 : Int) * 32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082E0LogY ^ 2) * q11EdgeS001G037082E0LogH1)) = q11EdgeS001G037082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 0 5 q11EdgeS001G037082E0LogH1 q11EdgeS001G037082E0LogH0 q11EdgeS001G037082E0LogH1_exact hBridge32
theorem q11EdgeS001G037082E0LogP0_exact : (q11EdgeS001G037082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082E0LogP0 := by
  have hBridge1 : q11EdgeS001G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082E0LogP1_exact : (q11EdgeS001G037082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082E0LogP1 := by
  have hBridge1 : q11EdgeS001G037082E0LogP1 = N3.frac (94284524046815258797809) (3579533090875081987254001) := rfl
  have hBridge2 : q11EdgeS001G037082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt4 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge8 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge10 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94284524046815258797809 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1 * 3579533090875081987254001 := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogP0 * (q11EdgeS001G037082E0LogY ^ 2)) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94284524046815258797809 : Int) * 3579533090875081987254001 = (94284524046815258797809 : Int) * 3579533090875081987254001 := rfl
  have hBridge19 : (q11EdgeS001G037082E0LogP0 * (q11EdgeS001G037082E0LogY ^ 2)) = q11EdgeS001G037082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 0 q11EdgeS001G037082E0LogP0 q11EdgeS001G037082E0LogP1 q11EdgeS001G037082E0LogP0_exact hBridge19
theorem q11EdgeS001G037082E0LogP2_exact : (q11EdgeS001G037082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082E0LogP2 := by
  have hBridge1 : q11EdgeS001G037082E0LogP2 = N3.frac (8889571474734484785568136072137832975943200481) (12813057148669717960443078113202591568624490508001) := rfl
  have hBridge2 : q11EdgeS001G037082E0LogP1 = N3.frac (94284524046815258797809) (3579533090875081987254001) := rfl
  have hBridge3 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt4 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge8 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge10 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge9.trans hBridge8
  have hInt11 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12813057148669717960443078113202591568624490508001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94284524046815258797809 : Int) * (94284524046815258797809 : Int) * (12813057148669717960443078113202591568624490508001 : Int) = (8889571474734484785568136072137832975943200481 : Int) * 3579533090875081987254001 * 3579533090875081987254001 := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogP1 * (q11EdgeS001G037082E0LogY ^ 2)) = N3.frac (8889571474734484785568136072137832975943200481) (12813057148669717960443078113202591568624490508001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12813057148669717960443078113202591568624490508001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12813057148669717960443078113202591568624490508001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8889571474734484785568136072137832975943200481 : Int) * 12813057148669717960443078113202591568624490508001 = (8889571474734484785568136072137832975943200481 : Int) * 12813057148669717960443078113202591568624490508001 := rfl
  have hBridge19 : (q11EdgeS001G037082E0LogP1 * (q11EdgeS001G037082E0LogY ^ 2)) = q11EdgeS001G037082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 1 q11EdgeS001G037082E0LogP1 q11EdgeS001G037082E0LogP2 q11EdgeS001G037082E0LogP1_exact hBridge19
theorem q11EdgeS001G037082E0LogP3_exact : (q11EdgeS001G037082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082E0LogP3 := by
  have hBridge1 : q11EdgeS001G037082E0LogP3 = N3.frac (838149015475486513583849294548636783613876442293557156568007930546129) (45864762058936780432830289696036815621014406605033426724716343691509762001) := rfl
  have hBridge2 : q11EdgeS001G037082E0LogP2 = N3.frac (8889571474734484785568136072137832975943200481) (12813057148669717960443078113202591568624490508001) := rfl
  have hBridge3 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt4 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge8 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge10 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge9.trans hBridge8
  have hInt11 : (12813057148669717960443078113202591568624490508001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45864762058936780432830289696036815621014406605033426724716343691509762001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8889571474734484785568136072137832975943200481 : Int) * (94284524046815258797809 : Int) * (45864762058936780432830289696036815621014406605033426724716343691509762001 : Int) = (838149015475486513583849294548636783613876442293557156568007930546129 : Int) * 12813057148669717960443078113202591568624490508001 * 3579533090875081987254001 := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogP2 * (q11EdgeS001G037082E0LogY ^ 2)) = N3.frac (838149015475486513583849294548636783613876442293557156568007930546129) (45864762058936780432830289696036815621014406605033426724716343691509762001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45864762058936780432830289696036815621014406605033426724716343691509762001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45864762058936780432830289696036815621014406605033426724716343691509762001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (838149015475486513583849294548636783613876442293557156568007930546129 : Int) * 45864762058936780432830289696036815621014406605033426724716343691509762001 = (838149015475486513583849294548636783613876442293557156568007930546129 : Int) * 45864762058936780432830289696036815621014406605033426724716343691509762001 := rfl
  have hBridge19 : (q11EdgeS001G037082E0LogP2 * (q11EdgeS001G037082E0LogY ^ 2)) = q11EdgeS001G037082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 2 q11EdgeS001G037082E0LogP2 q11EdgeS001G037082E0LogP3 q11EdgeS001G037082E0LogP2_exact hBridge19
theorem q11EdgeS001G037082E0LogP4_exact : (q11EdgeS001G037082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082E0LogP4 := by
  have hBridge1 : q11EdgeS001G037082E0LogP4 = N3.frac (79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361) (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001) := rfl
  have hBridge2 : q11EdgeS001G037082E0LogP3 = N3.frac (838149015475486513583849294548636783613876442293557156568007930546129) (45864762058936780432830289696036815621014406605033426724716343691509762001) := rfl
  have hBridge3 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt4 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge8 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge10 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge9.trans hBridge8
  have hInt11 : (45864762058936780432830289696036815621014406605033426724716343691509762001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (838149015475486513583849294548636783613876442293557156568007930546129 : Int) * (94284524046815258797809 : Int) * (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 : Int) = (79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361 : Int) * 45864762058936780432830289696036815621014406605033426724716343691509762001 * 3579533090875081987254001 := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogP3 * (q11EdgeS001G037082E0LogY ^ 2)) = N3.frac (79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361) (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361 : Int) * 164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 = (79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361 : Int) * 164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 := rfl
  have hBridge19 : (q11EdgeS001G037082E0LogP3 * (q11EdgeS001G037082E0LogY ^ 2)) = q11EdgeS001G037082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 3 q11EdgeS001G037082E0LogP3 q11EdgeS001G037082E0LogP4 q11EdgeS001G037082E0LogP3_exact hBridge19
theorem q11EdgeS001G037082E0LogP5_exact : (q11EdgeS001G037082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082E0LogP5 := by
  have hBridge1 : q11EdgeS001G037082E0LogP5 = N3.frac (7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049) (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001) := rfl
  have hBridge2 : q11EdgeS001G037082E0LogP4 = N3.frac (79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361) (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001) := rfl
  have hBridge3 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt4 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge8 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge10 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge9.trans hBridge8
  have hInt11 : (164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79024481004413042672286486520684843265154986564188666498106241932025060146524949097358631361 : Int) * (94284524046815258797809 : Int) * (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 : Int) = (7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049 : Int) * 164174433495076162904846848677525674481362816861304684609324328659340720611050066665719347045016001 * 3579533090875081987254001 := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogP4 * (q11EdgeS001G037082E0LogY ^ 2)) = N3.frac (7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049) (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049 : Int) * 587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 = (7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049 : Int) * 587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 := rfl
  have hBridge19 : (q11EdgeS001G037082E0LogP4 * (q11EdgeS001G037082E0LogY ^ 2)) = q11EdgeS001G037082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 4 q11EdgeS001G037082E0LogP4 q11EdgeS001G037082E0LogP5 q11EdgeS001G037082E0LogP4_exact hBridge19
theorem q11EdgeS001G037082E0LogP6_exact : (q11EdgeS001G037082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082E0LogP6 := by
  have hBridge1 : q11EdgeS001G037082E0LogP6 = N3.frac (702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641) (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001) := rfl
  have hBridge2 : q11EdgeS001G037082E0LogP5 = N3.frac (7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049) (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001) := rfl
  have hBridge3 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hInt4 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge8 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge10 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge9.trans hBridge8
  have hInt11 : (587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7450785579547677157332357270153053078983336493159771093487754580563419209632289502540752721031991724106698465488049 : Int) * (94284524046815258797809 : Int) * (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 : Int) = (702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641 : Int) * 587667817371295566707300889856717803856018285130256426221938400644069550457808645982779120271075974138627650470655096270001 * 3579533090875081987254001 := rfl
  have hBridge15 : (q11EdgeS001G037082E0LogP5 * (q11EdgeS001G037082E0LogY ^ 2)) = N3.frac (702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641) (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641 : Int) * 2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 = (702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641 : Int) * 2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 := rfl
  have hBridge19 : (q11EdgeS001G037082E0LogP5 * (q11EdgeS001G037082E0LogY ^ 2)) = q11EdgeS001G037082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0LogY ^ 2) 5 q11EdgeS001G037082E0LogP5 q11EdgeS001G037082E0LogP6 q11EdgeS001G037082E0LogP5_exact hBridge19
def q11EdgeS001G037082E0LogPositive : QI := ⟨((120393385095 : Rat) / 68719476736), ((1926294161767 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082E0LogPositive_exact : logPos q11EdgeS001G037082E0LogArgument q11EdgeS001G037082E0LogK = q11EdgeS001G037082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082E0LogArgument q11EdgeS001G037082E0LogK q11EdgeS001G037082E0LogDown q11EdgeS001G037082E0LogUp q11EdgeS001G037082E0LogY q11EdgeS001G037082E0LogH0 q11EdgeS001G037082E0LogP6 q11EdgeS001G037082E0LogPositive
    q11EdgeS001G037082E0LogDown_exact q11EdgeS001G037082E0LogUp_exact q11EdgeS001G037082E0LogY_exact q11EdgeS001G037082E0LogH0_exact q11EdgeS001G037082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E0LogDown = N3.frac (792453776473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082E0LogUp = N3.frac (396226888237) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082E0LogY = N3.frac (-307057851303) (1891965404249) := rfl
  have hBridge7 : q11EdgeS001G037082E0LogH0 = N3.frac (32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436) (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055) := rfl
  have hBridge8 : q11EdgeS001G037082E0LogP6 = N3.frac (702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641) (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792453776473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792453776472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1891965404249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891965404248 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-307057851303 : Int) * 1 < (0 : Int) * 1891965404249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307057851302 rfl
  have hBridge16 : q11EdgeS001G037082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082E0LogY) = N3.frac (307057851303) (1891965404249) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-307057851303) (1891965404249))
  have hInt18 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-307057851303 : Int) * (32610084652629847637919072375461348857079659737430641324301924627929669785216664234161054582135428242836252700798776824836436 : Int) * (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 : Int) = (-10013182524245458163903700309812105843380975158481813887033427372679542145650950434050703470835007125597040656779602963604908842584476108 : Int) * 1891965404249 * 32321729955421256168901548942119479212081005682164103442206612035423825275179475529052851614909178577624520775886030294850055 := rfl
  have hBridge22 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0) = N3.frac (-10013182524245458163903700309812105843380975158481813887033427372679542145650950434050703470835007125597040656779602963604908842584476108) (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10013182524245458163903700309812105843380975158481813887033427372679542145650950434050703470835007125597040656779602963604908842584476108 : Int) * (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 : Int) = (-20026365048490916327807400619624211686761950316963627774066854745359084291301900868101406941670014251194081313559205927209817685168952216 : Int) * 1 * 61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) = N3.frac (-20026365048490916327807400619624211686761950316963627774066854745359084291301900868101406941670014251194081313559205927209817685168952216) (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3979893771578402167212466496101157497201979733798255683706343521416446011285088745406421239432157892207695107891825049690017319008955792411296577311851878880249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307057851303 : Int) * (702493772142527331238262236868893679263239785913234673017159063691116798846766880603064295313870378361189496461803321261544105904196884641 : Int) * (3979893771578402167212466496101157497201979733798255683706343521416446011285088745406421239432157892207695107891825049690017319008955792411296577311851878880249 : Int) = (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223 : Int) * 1891965404249 * 2103576398722886818669580534387209093036652941689904759603922036766307289269163734866263690649629993570398943453828457409792062515915628679663524001 := rfl
  have hBridge32 : ((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) = N3.frac (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223) (3979893771578402167212466496101157497201979733798255683706343521416446011285088745406421239432157892207695107891825049690017319008955792411296577311851878880249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1891965404249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-307057851303 : Int) * (-307057851303 : Int) * (3579533090875081987254001 : Int) = (94284524046815258797809 : Int) * 1891965404249 * 1891965404249 := rfl
  have hBridge37 : (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) = N3.frac (94284524046815258797809) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082E0LogY ^ 2) = (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogY) := pow_two q11EdgeS001G037082E0LogY
  have hBridge39 : (q11EdgeS001G037082E0LogY ^ 2) = N3.frac (94284524046815258797809) (3579533090875081987254001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3579533090875081987254001 - (94284524046815258797809 : Int) * 1) * (3579533090875081987254001 : Int) = (3485248566828266728456192 : Int) * 1 * 3579533090875081987254001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2)) = N3.frac (3485248566828266728456192) (3579533090875081987254001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3979893771578402167212466496101157497201979733798255683706343521416446011285088745406421239432157892207695107891825049690017319008955792411296577311851878880249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3579533090875081987254001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3875063789431647014623656959402423387699984745921713368183389024898933090265757944275650726629286504525752730330321444461912989015176358473795646318723683319808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3485248566828266728456192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223 : Int) * 3579533090875081987254001 * (3875063789431647014623656959402423387699984745921713368183389024898933090265757944275650726629286504525752730330321444461912989015176358473795646318723683319808 : Int) = (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223 : Int) * 3979893771578402167212466496101157497201979733798255683706343521416446011285088745406421239432157892207695107891825049690017319008955792411296577311851878880249 * (3485248566828266728456192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))) = N3.frac (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223) (3875063789431647014623656959402423387699984745921713368183389024898933090265757944275650726629286504525752730330321444461912989015176358473795646318723683319808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3875063789431647014623656959402423387699984745921713368183389024898933090265757944275650726629286504525752730330321444461912989015176358473795646318723683319808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223 : Int) * (1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 : Int) = (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223 : Int) * 1 * 3875063789431647014623656959402423387699984745921713368183389024898933090265757944275650726629286504525752730330321444461912989015176358473795646318723683319808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2)))) = N3.frac (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223) (1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G037082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G037082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G037082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396226888237 : Int) * 1099511627776 - (792453776473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G037082E0LogUp - q11EdgeS001G037082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792453776473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792453776473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792453776473 : Int) = (1 : Int) * 1099511627776 * (792453776473 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082E0LogUp - q11EdgeS001G037082E0LogDown) / q11EdgeS001G037082E0LogDown) = N3.frac (1) (792453776473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20026365048490916327807400619624211686761950316963627774066854745359084291301900868101406941670014251194081313559205927209817685168952216 : Int) * 1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 - (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223 : Int) * 61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695) * (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) = (-34898430053880171781080169186132833637085470898234074650464682145700361976065123061152404548487733661999000109800474916560098355433737820586706217508893188208001 : Int) * 61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 * 1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) = N3.frac (-34898430053880171781080169186132833637085470898234074650464682145700361976065123061152404548487733661999000109800474916560098355433737820586706217508893188208001) (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34898430053880171781080169186132833637085470898234074650464682145700361976065123061152404548487733661999000109800474916560098355433737820586706217508893188208001 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720) * (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 : Int) = (17804690075608705082873530766091448870364915278004876473076313678796252734562540002864856477154796701913643358249730146262688376399330288090135110564720328208924447429109050447 : Int) * 106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) + ((q11EdgeS001G037082E0LogK : Rat) * L2.lo)) = N3.frac (17804690075608705082873530766091448870364915278004876473076313678796252734562540002864856477154796701913643358249730146262688376399330288090135110564720328208924447429109050447) (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20026365048490916327807400619624211686761950316963627774066854745359084291301900868101406941670014251194081313559205927209817685168952216 : Int) * 1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 + (215706228227823720997971752792608919673328456776979566287046654146365648342295906706520871356634890352246473230773848839158748442906971367732022537223 : Int) * 61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695) * (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) = (-34898430030152486676019559876355940829898489734167944404996929854125230019964901743499854810770437812769162171053362861174974983126275491866939367058370709113471 : Int) * 61151594881135589676683204066559338790342191919990073978191085148181346294800880085352281549687856523035907275884112437947844970914883695 * 1937531894715823507311828479701211693849992372960856684091694512449466545132878972137825363314643252262876365165160722230956494507588179236897823159361841659904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) = N3.frac (-34898430030152486676019559876355940829898489734167944404996929854125230019964901743499854810770437812769162171053362861174974983126275491866939367058370709113471) (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792453776473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34898430030152486676019559876355940829898489734167944404996929854125230019964901743499854810770437812769162171053362861174974983126275491866939367058370709113471 : Int) * 792453776473 + (1 : Int) * 106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720) * (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) = (-34898430030018012896761848073474389687386686051685817600544929692138182940054404363038583486713551674966976677152675761074566298373905406233015528763500366088831 : Int) * 106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 * 792453776473 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) + ((q11EdgeS001G037082E0LogUp - q11EdgeS001G037082E0LogDown) / q11EdgeS001G037082E0LogDown)) = N3.frac (-34898430030018012896761848073474389687386686051685817600544929692138182940054404363038583486713551674966976677152675761074566298373905406233015528763500366088831) (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34898430030018012896761848073474389687386686051685817600544929692138182940054404363038583486713551674966976677152675761074566298373905406233015528763500366088831 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720) * (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 : Int) = (17804690077884377889101979049791109632046017701262604761670082866256267114911303305922334718285731132745053252963581625994143860533249425427037586907793684045149779767565652913 : Int) * 106564254209370292902150566383566643161749580512847117625043198184720659982308343467580394982305378874458200084083839722702607197917349858029380273764901291294720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) + ((q11EdgeS001G037082E0LogUp - q11EdgeS001G037082E0LogDown) / q11EdgeS001G037082E0LogDown)) + ((q11EdgeS001G037082E0LogK : Rat) * L2.hi)) = N3.frac (17804690077884377889101979049791109632046017701262604761670082866256267114911303305922334718285731132745053252963581625994143860533249425427037586907793684045149779767565652913) (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926294161520 : Int) * 10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 ≤ (17804690075608705082873530766091448870364915278004876473076313678796252734562540002864856477154796701913643358249730146262688376399330288090135110564720328208924447429109050447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4841252636772636210915002227242703026645805624654344722640996834498255601718994560226288474922994268503398244002580656215963060947038259956454051609220362981030422394670415872 rfl
  have hInt115 : (17804690075608705082873530766091448870364915278004876473076313678796252734562540002864856477154796701913643358249730146262688376399330288090135110564720328208924447429109050447 : Int) * 1099511627776 < ((1926294161520 : Int)+1) * 10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5321506591873670103758475554393214938456350109679372397056878968945716030504930407308768114423450707774735156350263555620146786876805682497824920421886709018969577605329584127 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) + ((q11EdgeS001G037082E0LogK : Rat) * L2.lo))) = N3.frac (1926294161520) 1099511627776 := root129_rdn_cert (1926294161520 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926294161767 : Int)-1) * 10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 < (17804690077884377889101979049791109632046017701262604761670082866256267114911303305922334718285731132745053252963581625994143860533249425427037586907793684045149779767565652913 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6931193851600286530486919519791815225798446342217786592356847436917960007895751142177518687065104469982199971041795254300512763936767893941744230019865477964021963320866111487 rfl
  have hInt119 : (17804690077884377889101979049791109632046017701262604761670082866256267114911303305922334718285731132745053252963581625994143860533249425427037586907793684045149779767565652913 : Int) * 1099511627776 ≤ (1926294161767 : Int) * 10162759228646306314673477781635917965102155734333717119697875803443971632223924967535056589346444976278133400352844211836109847823843942454278972031107072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3231565377046019784186558261844102739303709392115930527341028366526011624328173825357537902281340506295933429311048957535597083887076048512534742011241594035978036679133888512 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) + ((q11EdgeS001G037082E0LogUp - q11EdgeS001G037082E0LogDown) / q11EdgeS001G037082E0LogDown)) + ((q11EdgeS001G037082E0LogK : Rat) * L2.hi))) = N3.frac (1926294161767) 1099511627776 := root129_rup_cert (1926294161767 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082E0LogPositive.lo = N3.frac (120393385095) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G037082E0LogPositive.hi = N3.frac (1926294161767) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926294161520 : Int) * 68719476736 = (120393385095 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) + ((q11EdgeS001G037082E0LogK : Rat) * L2.lo))) = q11EdgeS001G037082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926294161767 : Int) * 1099511627776 = (1926294161767 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082E0LogY * q11EdgeS001G037082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082E0LogY) * q11EdgeS001G037082E0LogP6) / ((1 : Rat) - (q11EdgeS001G037082E0LogY ^ 2))))) + ((q11EdgeS001G037082E0LogUp - q11EdgeS001G037082E0LogDown) / q11EdgeS001G037082E0LogDown)) + ((q11EdgeS001G037082E0LogK : Rat) * L2.hi))) = q11EdgeS001G037082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082E0LogValue : QI := ⟨((120393385095 : Rat) / 68719476736), ((1926294161767 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082E0LogValue_exact : logI q11EdgeS001G037082E0LogArgument = q11EdgeS001G037082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082E0LogArgument q11EdgeS001G037082E0LogK q11EdgeS001G037082E0LogPositive q11EdgeS001G037082E0LogValue q11EdgeS001G037082E0LogK_exact q11EdgeS001G037082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E0LogArgument = N3.frac (35441735026760123969070409471794536699521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (35441735026760123969070409471794536699521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35441735026760123969070409471794536699520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082E0LogPositive.lo = N3.frac (120393385095) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G037082E0LogPositive.hi = N3.frac (1926294161767) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082E0LogValue.lo = N3.frac (120393385095) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G037082E0LogValue.hi = N3.frac (1926294161767) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (120393385095 : Int) * 68719476736 = (120393385095 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G037082E0LogPositive.lo = q11EdgeS001G037082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1926294161767 : Int) * 1099511627776 = (1926294161767 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082E0LogPositive.hi = q11EdgeS001G037082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082E0AtanMagnitude : Rat := ((187958440810476208961 : Rat) / 10647044418750000000)
def q11EdgeS001G037082E0AtanReduced : Rat := ((10647044418750000000 : Rat) / 187958440810476208961)
def q11EdgeS001G037082E0AtanRatio : Rat := ((10647044418750000000 : Rat) / 187958440810476208961)
def q11EdgeS001G037082E0AtanDown : Rat := ((62282646575 : Rat) / 1099511627776)
def q11EdgeS001G037082E0AtanUp : Rat := ((3892665411 : Rat) / 68719476736)
def q11EdgeS001G037082E0AtanIndex : Nat := 0
theorem q11EdgeS001G037082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082E0AtanArgument = q11EdgeS001G037082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082E0AtanArgument = N3.frac (187958440810476208961) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (187958440810476208961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187958440810476208961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082E0AtanMagnitude = N3.frac (187958440810476208961) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187958440810476208961 : Int) * 10647044418750000000 = (187958440810476208961 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082E0AtanArgument = q11EdgeS001G037082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082E0AtanMagnitude = q11EdgeS001G037082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G037082E0AtanMagnitude = N3.frac (187958440810476208961) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (187958440810476208961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177311396391726208960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (187958440810476208961 : Int) = (10647044418750000000 : Int) * 1 * (187958440810476208961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082E0AtanMagnitude) = N3.frac (10647044418750000000) (187958440810476208961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082E0AtanReduced = N3.frac (10647044418750000000) (187958440810476208961) := rfl
  have hInt14 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 187958440810476208961 = (10647044418750000000 : Int) * 187958440810476208961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082E0AtanMagnitude) = q11EdgeS001G037082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082E0AtanIndex_exact : atIdx q11EdgeS001G037082E0AtanReduced = q11EdgeS001G037082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G037082E0AtanReduced = N3.frac (10647044418750000000) (187958440810476208961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (187958440810476208961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187958440810476208960 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10647044418750000000 : Int) * 8 < (1 : Int) * 187958440810476208961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102782085460476208960 rfl
  have hBridge13 : q11EdgeS001G037082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082E0AtanIndex]
theorem q11EdgeS001G037082E0AtanRatio_exact : (q11EdgeS001G037082E0AtanReduced - (q11EdgeS001G037082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082E0AtanReduced * ((q11EdgeS001G037082E0AtanIndex : Rat) / 4)) = q11EdgeS001G037082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G037082E0AtanReduced = N3.frac (10647044418750000000) (187958440810476208961) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 1 - (0 : Int) * 187958440810476208961) * (187958440810476208961 : Int) = (10647044418750000000 : Int) * 187958440810476208961 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082E0AtanReduced - ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (10647044418750000000) (187958440810476208961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 187958440810476208961 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082E0AtanReduced * ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082E0AtanReduced * ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10647044418750000000 : Int) * 1 * (187958440810476208961 : Int) = (10647044418750000000 : Int) * 187958440810476208961 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082E0AtanReduced - ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082E0AtanReduced * ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10647044418750000000) (187958440810476208961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082E0AtanRatio = N3.frac (10647044418750000000) (187958440810476208961) := rfl
  have hInt35 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (187958440810476208961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10647044418750000000 : Int) * 187958440810476208961 = (10647044418750000000 : Int) * 187958440810476208961 := rfl
  have hBridge38 : ((q11EdgeS001G037082E0AtanReduced - ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082E0AtanReduced * ((q11EdgeS001G037082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082E0AtanDown_exact : rdn q11EdgeS001G037082E0AtanRatio = q11EdgeS001G037082E0AtanDown := by
  have hBridge1 : q11EdgeS001G037082E0AtanRatio = N3.frac (10647044418750000000) (187958440810476208961) := rfl
  have hInt2 : 0 < (187958440810476208961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62282646575 : Int) * 187958440810476208961 ≤ (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76241995036189041425 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 < ((62282646575 : Int)+1) * 187958440810476208961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111716445774287167535 rfl
  have hBridge5 : (rdn q11EdgeS001G037082E0AtanRatio) = N3.frac (62282646575) 1099511627776 := root129_rdn_cert (62282646575 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62282646575 : Int) * 1099511627776 = (62282646575 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082E0AtanRatio) = q11EdgeS001G037082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082E0AtanUp_exact : rup q11EdgeS001G037082E0AtanRatio = q11EdgeS001G037082E0AtanUp := by
  have hBridge1 : q11EdgeS001G037082E0AtanRatio = N3.frac (10647044418750000000) (187958440810476208961) := rfl
  have hInt2 : 0 < (187958440810476208961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62282646576 : Int)-1) * 187958440810476208961 < (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76241995036189041424 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 ≤ (62282646576 : Int) * 187958440810476208961 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111716445774287167536 rfl
  have hBridge5 : (rup q11EdgeS001G037082E0AtanRatio) = N3.frac (62282646576) 1099511627776 := root129_rup_cert (62282646576 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082E0AtanUp = N3.frac (3892665411) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62282646576 : Int) * 68719476736 = (3892665411 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082E0AtanRatio) = q11EdgeS001G037082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082E0AtanH0 : Rat := ((1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G037082E0AtanH1 : Rat := ((492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G037082E0AtanH2 : Rat := ((1221625671973122486726215851686600027206187015669001170229876437057281657893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G037082E0AtanH3 : Rat := ((144328512584989017243818501327545828154905129183999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G037082E0AtanH4 : Rat := ((13263271863181443688692311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082E0AtanP1 : Rat := ((3879128064386359230625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082E0AtanP2 : Rat := ((15047634539909861964755044975089141937890625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082E0AtanP3 : Rat := ((58371701446393866081413223974003181436113581569914843410400390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082E0AtanP4 : Rat := ((226431305246688283174968679678207444361408691540368973128915103296809646045074462890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082E0AtanP5 : Rat := ((878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082E0AtanP6 : Rat := ((3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082E0AtanH6_exact : hsum (-q11EdgeS001G037082E0AtanDown ^ 2) 6 0 = q11EdgeS001G037082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge8 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (-3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082E0AtanH5_exact : hsum (-q11EdgeS001G037082E0AtanDown ^ 2) 5 1 = q11EdgeS001G037082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge8 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (-3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3879128064386359230625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH6)) = q11EdgeS001G037082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E0AtanDown ^ 2) 5 0 q11EdgeS001G037082E0AtanH6 q11EdgeS001G037082E0AtanH5 q11EdgeS001G037082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c69d159c92ca5893 : q11EdgeS001G037082E0AtanH4 = N3.frac (13263271863181443688692311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanH4_exact : hsum (-q11EdgeS001G037082E0AtanDown ^ 2) 4 2 = q11EdgeS001G037082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge8 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (-3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E0AtanH4 = N3.frac (13263271863181443688692311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c69d159c92ca5893
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3879128064386359230625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3879128064386359230625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH5) = N3.frac (-3879128064386359230625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3879128064386359230625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13263271863181443688692311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH5)) = N3.frac (13263271863181443688692311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13263271863181443688692311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13263271863181443688692311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH5)) = q11EdgeS001G037082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E0AtanDown ^ 2) 4 1 q11EdgeS001G037082E0AtanH5 q11EdgeS001G037082E0AtanH4 q11EdgeS001G037082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c7de097812c56c3e : q11EdgeS001G037082E0AtanH3 = N3.frac (144328512584989017243818501327545828154905129183999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanH3_exact : hsum (-q11EdgeS001G037082E0AtanDown ^ 2) 3 3 = q11EdgeS001G037082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge8 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (-3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E0AtanH3 = N3.frac (144328512584989017243818501327545828154905129183999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7de097812c56c3e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E0AtanH4 = N3.frac (13263271863181443688692311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c69d159c92ca5893
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3879128064386359230625 : Int) * (13263271863181443688692311 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-51449930110053094049471015909455827290313224375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH4) = N3.frac (-51449930110053094049471015909455827290313224375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-51449930110053094049471015909455827290313224375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144328512584989017243818501327545828154905129183999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH4)) = N3.frac (144328512584989017243818501327545828154905129183999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144328512584989017243818501327545828154905129183999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144328512584989017243818501327545828154905129183999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH4)) = q11EdgeS001G037082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E0AtanDown ^ 2) 3 2 q11EdgeS001G037082E0AtanH4 q11EdgeS001G037082E0AtanH3 q11EdgeS001G037082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_83f91605e75182b8 : q11EdgeS001G037082E0AtanH2 = N3.frac (1221625671973122486726215851686600027206187015669001170229876437057281657893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanH2_exact : hsum (-q11EdgeS001G037082E0AtanDown ^ 2) 2 4 = q11EdgeS001G037082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge8 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (-3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E0AtanH2 = N3.frac (1221625671973122486726215851686600027206187015669001170229876437057281657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83f91605e75182b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E0AtanH3 = N3.frac (144328512584989017243818501327545828154905129183999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c7de097812c56c3e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3879128064386359230625 : Int) * (144328512584989017243818501327545828154905129183999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-559868783659570735001863265648500852451864973160553549679332087700769375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH3) = N3.frac (-559868783659570735001863265648500852451864973160553549679332087700769375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-559868783659570735001863265648500852451864973160553549679332087700769375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221625671973122486726215851686600027206187015669001170229876437057281657893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH3)) = N3.frac (1221625671973122486726215851686600027206187015669001170229876437057281657893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221625671973122486726215851686600027206187015669001170229876437057281657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221625671973122486726215851686600027206187015669001170229876437057281657893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH3)) = q11EdgeS001G037082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E0AtanDown ^ 2) 2 3 q11EdgeS001G037082E0AtanH3 q11EdgeS001G037082E0AtanH2 q11EdgeS001G037082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ccf07dbc659a8914 : q11EdgeS001G037082E0AtanH1 = N3.frac (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanH1_exact : hsum (-q11EdgeS001G037082E0AtanDown ^ 2) 1 5 = q11EdgeS001G037082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge8 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (-3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E0AtanH1 = N3.frac (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ccf07dbc659a8914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E0AtanH2 = N3.frac (1221625671973122486726215851686600027206187015669001170229876437057281657893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83f91605e75182b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3879128064386359230625 : Int) * (1221625671973122486726215851686600027206187015669001170229876437057281657893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-947768485665156809340883124889915885950799492409503331580259026006694113859090197909892787714625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH2) = N3.frac (-947768485665156809340883124889915885950799492409503331580259026006694113859090197909892787714625) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-947768485665156809340883124889915885950799492409503331580259026006694113859090197909892787714625 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH2)) = N3.frac (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH2)) = q11EdgeS001G037082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E0AtanDown ^ 2) 1 4 q11EdgeS001G037082E0AtanH2 q11EdgeS001G037082E0AtanH1 q11EdgeS001G037082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_678ca70818fa9b71 : q11EdgeS001G037082E0AtanH0 = N3.frac (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanH0_exact : hsum (-q11EdgeS001G037082E0AtanDown ^ 2) 0 6 = q11EdgeS001G037082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge8 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (-3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082E0AtanH0 = N3.frac (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_678ca70818fa9b71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082E0AtanH1 = N3.frac (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ccf07dbc659a8914
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3879128064386359230625 : Int) * (492465236812065072223909131000276622587273945171977286526186352380926062541468876857394349294634431 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1910335720852356005462220690870890028024609862537607056907052128146876045534900814448611093683840774548469054201794649375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH1) = N3.frac (-1910335720852356005462220690870890028024609862537607056907052128146876045534900814448611093683840774548469054201794649375) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1910335720852356005462220690870890028024609862537607056907052128146876045534900814448611093683840774548469054201794649375 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH1)) = N3.frac (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082E0AtanDown ^ 2)) * q11EdgeS001G037082E0AtanH1)) = q11EdgeS001G037082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082E0AtanDown ^ 2) 0 5 q11EdgeS001G037082E0AtanH1 q11EdgeS001G037082E0AtanH0 q11EdgeS001G037082E0AtanH1_exact hBridge33
theorem q11EdgeS001G037082E0AtanP0_exact : (q11EdgeS001G037082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb8d60843d19280f : q11EdgeS001G037082E0AtanP1 = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanP1_exact : (q11EdgeS001G037082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G037082E0AtanP1 = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb8d60843d19280f
  have hBridge2 : q11EdgeS001G037082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge10 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3879128064386359230625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0AtanP0 * (q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3879128064386359230625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3879128064386359230625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E0AtanP0 * (q11EdgeS001G037082E0AtanDown ^ 2)) = q11EdgeS001G037082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0AtanDown ^ 2) 0 q11EdgeS001G037082E0AtanP0 q11EdgeS001G037082E0AtanP1 q11EdgeS001G037082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f916bc8cdb9e609 : q11EdgeS001G037082E0AtanP2 = N3.frac (15047634539909861964755044975089141937890625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanP2_exact : (q11EdgeS001G037082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G037082E0AtanP2 = N3.frac (15047634539909861964755044975089141937890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f916bc8cdb9e609
  have hBridge2 : q11EdgeS001G037082E0AtanP1 = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb8d60843d19280f
  have hBridge3 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge10 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3879128064386359230625 : Int) * (3879128064386359230625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15047634539909861964755044975089141937890625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0AtanP1 * (q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (15047634539909861964755044975089141937890625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15047634539909861964755044975089141937890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15047634539909861964755044975089141937890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E0AtanP1 * (q11EdgeS001G037082E0AtanDown ^ 2)) = q11EdgeS001G037082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0AtanDown ^ 2) 1 q11EdgeS001G037082E0AtanP1 q11EdgeS001G037082E0AtanP2 q11EdgeS001G037082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61d4d44820b08d3b : q11EdgeS001G037082E0AtanP3 = N3.frac (58371701446393866081413223974003181436113581569914843410400390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanP3_exact : (q11EdgeS001G037082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G037082E0AtanP3 = N3.frac (58371701446393866081413223974003181436113581569914843410400390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61d4d44820b08d3b
  have hBridge2 : q11EdgeS001G037082E0AtanP2 = N3.frac (15047634539909861964755044975089141937890625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f916bc8cdb9e609
  have hBridge3 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge10 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15047634539909861964755044975089141937890625 : Int) * (3879128064386359230625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (58371701446393866081413223974003181436113581569914843410400390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0AtanP2 * (q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (58371701446393866081413223974003181436113581569914843410400390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58371701446393866081413223974003181436113581569914843410400390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (58371701446393866081413223974003181436113581569914843410400390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E0AtanP2 * (q11EdgeS001G037082E0AtanDown ^ 2)) = q11EdgeS001G037082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0AtanDown ^ 2) 2 q11EdgeS001G037082E0AtanP2 q11EdgeS001G037082E0AtanP3 q11EdgeS001G037082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53aad136d29ae802 : q11EdgeS001G037082E0AtanP4 = N3.frac (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanP4_exact : (q11EdgeS001G037082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G037082E0AtanP4 = N3.frac (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53aad136d29ae802
  have hBridge2 : q11EdgeS001G037082E0AtanP3 = N3.frac (58371701446393866081413223974003181436113581569914843410400390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61d4d44820b08d3b
  have hBridge3 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge10 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58371701446393866081413223974003181436113581569914843410400390625 : Int) * (3879128064386359230625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0AtanP3 * (q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E0AtanP3 * (q11EdgeS001G037082E0AtanDown ^ 2)) = q11EdgeS001G037082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0AtanDown ^ 2) 3 q11EdgeS001G037082E0AtanP3 q11EdgeS001G037082E0AtanP4 q11EdgeS001G037082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0ef5816a76a038cd : q11EdgeS001G037082E0AtanP5 = N3.frac (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanP5_exact : (q11EdgeS001G037082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G037082E0AtanP5 = N3.frac (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ef5816a76a038cd
  have hBridge2 : q11EdgeS001G037082E0AtanP4 = N3.frac (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_53aad136d29ae802
  have hBridge3 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge10 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (226431305246688283174968679678207444361408691540368973128915103296809646045074462890625 : Int) * (3879128064386359230625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0AtanP4 * (q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E0AtanP4 * (q11EdgeS001G037082E0AtanDown ^ 2)) = q11EdgeS001G037082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0AtanDown ^ 2) 4 q11EdgeS001G037082E0AtanP4 q11EdgeS001G037082E0AtanP5 q11EdgeS001G037082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb586337a109cba0 : q11EdgeS001G037082E0AtanP6 = N3.frac (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanP6_exact : (q11EdgeS001G037082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G037082E0AtanP6 = N3.frac (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb586337a109cba0
  have hBridge2 : q11EdgeS001G037082E0AtanP5 = N3.frac (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0ef5816a76a038cd
  have hBridge3 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (62282646575 : Int) * (62282646575 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3879128064386359230625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082E0AtanDown ^ 2) = (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanDown) := pow_two q11EdgeS001G037082E0AtanDown
  have hBridge10 : (q11EdgeS001G037082E0AtanDown ^ 2) = N3.frac (3879128064386359230625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (878356030838062787208525038577444017975003314710386029083961369658822157890052733831803543553256988525390625 : Int) * (3879128064386359230625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082E0AtanP5 * (q11EdgeS001G037082E0AtanDown ^ 2)) = N3.frac (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082E0AtanP5 * (q11EdgeS001G037082E0AtanDown ^ 2)) = q11EdgeS001G037082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082E0AtanDown ^ 2) 5 q11EdgeS001G037082E0AtanP5 q11EdgeS001G037082E0AtanP6 q11EdgeS001G037082E0AtanP5_exact hBridge19
def q11EdgeS001G037082E0AtanSeries : QI := ⟨((1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Rat) / (9009 * 2 ^ 520)), ((1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G037082E0AtanShifted : QI := ⟨((1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Rat) / (9009 * 2 ^ 520)), ((1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G037082E0AtanPositive : QI := ⟨((4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G037082E0AtanValue : QI := ⟨((832446333953 : Rat) / 549755813888), ((416223166977 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_aca620903557877a : q11EdgeS001G037082E0AtanSeries.lo = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30041f1335dd4e0f : q11EdgeS001G037082E0AtanSeries.hi = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanSeries_exact : atser q11EdgeS001G037082E0AtanRatio = q11EdgeS001G037082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082E0AtanRatio q11EdgeS001G037082E0AtanDown q11EdgeS001G037082E0AtanUp q11EdgeS001G037082E0AtanH0 q11EdgeS001G037082E0AtanP6 q11EdgeS001G037082E0AtanSeries
    q11EdgeS001G037082E0AtanDown_exact q11EdgeS001G037082E0AtanUp_exact q11EdgeS001G037082E0AtanH0_exact q11EdgeS001G037082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E0AtanDown = N3.frac (62282646575) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082E0AtanUp = N3.frac (3892665411) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G037082E0AtanH0 = N3.frac (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_678ca70818fa9b71
  have hBridge7 : q11EdgeS001G037082E0AtanP6 = N3.frac (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb586337a109cba0
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (62282646575 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62282646575 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (62282646575 : Int) * (1787588829793375296626089765507216338882461504568114287334739881954521926012136047063895618729451676410532429122912218260193 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (111335763307438623876098538789310580846681780355058610172277602787330709340902168580098177264017389305418455890638578924648862010288975 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanH0) = N3.frac (111335763307438623876098538789310580846681780355058610172277602787330709340902168580098177264017389305418455890638578924648862010288975) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (62282646575 : Int) * (3407255529746939757544072409623774552861585523849913428846444252229043326164946333912974429116018988036353798799574375152587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (212212891949943048106933651874806179193356786076080391433189497307021661433893802668943723175645400302857376902292550068055093288421630859375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanP6) = N3.frac (212212891949943048106933651874806179193356786076080391433189497307021661433893802668943723175645400302857376902292550068055093288421630859375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (212212891949943048106933651874806179193356786076080391433189497307021661433893802668943723175645400302857376902292550068055093288421630859375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (212212891949943048106933651874806179193356786076080391433189497307021661433893802668943723175645400302857376902292550068055093288421630859375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanP6) / (13 : Rat)) = N3.frac (212212891949943048106933651874806179193356786076080391433189497307021661433893802668943723175645400302857376902292550068055093288421630859375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((111335763307438623876098538789310580846681780355058610172277602787330709340902168580098177264017389305418455890638578924648862010288975 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (212212891949943048106933651874806179193356786076080391433189497307021661433893802668943723175645400302857376902292550068055093288421630859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanH0) - ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanP6) / (13 : Rat))) = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((111335763307438623876098538789310580846681780355058610172277602787330709340902168580098177264017389305418455890638578924648862010288975 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (212212891949943048106933651874806179193356786076080391433189497307021661433893802668943723175645400302857376902292550068055093288421630859375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1749756825815252888285055062902689360854859943789581231764095259114362298539377229959162561082727999618637162145502251174670134452661065338788924675138389271675 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanH0) + ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanP6) / (13 : Rat))) = N3.frac (1749756825815252888285055062902689360854859943789581231764095259114362298539377229959162561082727999618637162145502251174670134452661065338788924675138389271675) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3892665411 : Int) * 1099511627776 - (62282646575 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082E0AtanUp - q11EdgeS001G037082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1749756825815252888285055062902689360854859943789581231764095259114362298539377229959162561082727999618637162145502251174670134452661065338788924675138389271675 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanH0) + ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G037082E0AtanUp - q11EdgeS001G037082E0AtanDown)) = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082E0AtanSeries.lo = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aca620903557877a
  have hBridge52 : q11EdgeS001G037082E0AtanSeries.hi = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30041f1335dd4e0f
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanH0) - ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanP6) / (13 : Rat))) = q11EdgeS001G037082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanH0) + ((q11EdgeS001G037082E0AtanDown * q11EdgeS001G037082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G037082E0AtanUp - q11EdgeS001G037082E0AtanDown)) = q11EdgeS001G037082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9daa85636f20918c : q11EdgeS001G037082E0AtanShifted.lo = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_323293d1dafa974d : q11EdgeS001G037082E0AtanShifted.hi = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanShifted_exact : atanS q11EdgeS001G037082E0AtanReduced = q11EdgeS001G037082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082E0AtanReduced q11EdgeS001G037082E0AtanRatio q11EdgeS001G037082E0AtanIndex q11EdgeS001G037082E0AtanSeries q11EdgeS001G037082E0AtanShifted
    q11EdgeS001G037082E0AtanIndex_exact q11EdgeS001G037082E0AtanRatio_exact q11EdgeS001G037082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E0AtanSeries.lo = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aca620903557877a
  have hBridge5 : q11EdgeS001G037082E0AtanSeries.hi = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30041f1335dd4e0f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082E0AtanSeries.lo) = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082E0AtanSeries.hi) = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082E0AtanShifted.lo = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9daa85636f20918c
  have hBridge17 : q11EdgeS001G037082E0AtanShifted.hi = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_323293d1dafa974d
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082E0AtanSeries.lo) = q11EdgeS001G037082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082E0AtanSeries.hi) = q11EdgeS001G037082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0f46a8f3429202d8 : q11EdgeS001G037082E0AtanPositive.lo = N3.frac (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5dc48a03b78b2caf : q11EdgeS001G037082E0AtanPositive.hi = N3.frac (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082E0AtanPositive_exact : atanP q11EdgeS001G037082E0AtanMagnitude = q11EdgeS001G037082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082E0AtanMagnitude q11EdgeS001G037082E0AtanReduced q11EdgeS001G037082E0AtanShifted q11EdgeS001G037082E0AtanPositive
    q11EdgeS001G037082E0AtanReduced_exact q11EdgeS001G037082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E0AtanMagnitude = N3.frac (187958440810476208961) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (187958440810476208961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177311396391726208960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082E0AtanShifted.lo = N3.frac (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9daa85636f20918c
  have hBridge24 : q11EdgeS001G037082E0AtanShifted.hi = N3.frac (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_323293d1dafa974d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1749756825843376720974851836915206170298066579038070352431363984212452443588642203954189829554391837301136161313681131997142886718326156151683632837462757467259 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082E0AtanShifted.hi) = N3.frac (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1749756825815252594157986820281624684644818445308216869771589757666939772138733962427139813705917500462636840700977431414345747875186671014429626922758018177925 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082E0AtanShifted.lo) = N3.frac (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082E0AtanPositive.lo = N3.frac (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f46a8f3429202d8
  have hBridge46 : q11EdgeS001G037082E0AtanPositive.hi = N3.frac (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dc48a03b78b2caf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082E0AtanShifted.hi) = q11EdgeS001G037082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082E0AtanShifted.lo) = q11EdgeS001G037082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082E0AtanValue_exact : atanI q11EdgeS001G037082E0AtanArgument = q11EdgeS001G037082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082E0AtanArgument q11EdgeS001G037082E0AtanMagnitude q11EdgeS001G037082E0AtanPositive q11EdgeS001G037082E0AtanValue
    q11EdgeS001G037082E0AtanMagnitude_exact q11EdgeS001G037082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E0AtanArgument = N3.frac (187958440810476208961) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (187958440810476208961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187958440810476208961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082E0AtanPositive.lo = N3.frac (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f46a8f3429202d8
  have hBridge10 : q11EdgeS001G037082E0AtanPositive.hi = N3.frac (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5dc48a03b78b2caf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1664892667906 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2441519673957653453593440467019203054918081813048077726661959498434142872181404480624649186536529142427250964844931498266170559459279762707716468484046731200112748749737951232 rfl
  have hInt13 : (4465404781215764173194105078406331056065407496029367188672648858807914730696116756078458151900894386448273765342842910828729451460025971145202146222594597804368847502337405557 : Int) * 1099511627776 < ((1664892667906 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 507477924695980757101442130852781021313891006232119342183537695083664064999566825869688839639877912749982848885587369706033266962908387894027202021222107199887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G037082E0AtanPositive.lo) = N3.frac (1664892667906) 1099511627776 := root129_rdn_cert (1664892667906 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1664892667908 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2441550531628410161071854344277307052374797763736263130747998581784117143211250821671067472318443464772637798170576889811305507431210570265295726843357816505878453218101428223 rfl
  have hInt17 : (4465404781218446298950509709251770313015683679584699769372161825258891127975188091373806930835043942157390669612967471260903494640153507228651994959303082206033838743047343499 : Int) * 1099511627776 ≤ (1664892667908 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 507447067025224049623028253594677023857175055543933938097498611733689793969720484823270553857963590404596015559941978160898318990977580336447943661911021894121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G037082E0AtanPositive.hi) = N3.frac (1664892667908) 1099511627776 := root129_rup_cert (1664892667908 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082E0AtanValue.lo = N3.frac (832446333953) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G037082E0AtanValue.hi = N3.frac (416223166977) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664892667906 : Int) * 549755813888 = (832446333953 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082E0AtanPositive.lo) = q11EdgeS001G037082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664892667908 : Int) * 274877906944 = (416223166977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082E0AtanPositive.hi) = q11EdgeS001G037082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082E0 : EV := ⟨⟨((-100822842153 : Rat) / 1099511627776), ((-100822841855 : Rat) / 1099511627776)⟩, ⟨((120393385095 : Rat) / 137438953472), ((1926294161767 : Rat) / 2199023255552)⟩, ⟨((832446333953 : Rat) / 549755813888), ((416223166977 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G037082E0AtU_exact : edge q11EdgeS001G037082E0U q11EdgeS001G037082Y = q11EdgeS001G037082E0 := by
  refine q11Edge082_exact q11EdgeS001G037082E0U q11EdgeS001G037082Y q11EdgeS001G037082E0LogArgument q11EdgeS001G037082E0AtanArgument q11EdgeS001G037082E0LogValue q11EdgeS001G037082E0AtanValue q11EdgeS001G037082E0
    q11EdgeS001G037082E0LogArgument_exact q11EdgeS001G037082E0AtanArgument_exact q11EdgeS001G037082E0LogValue_exact q11EdgeS001G037082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082E0U = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (187958440810476208961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187958440810476208961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082E0LogValue.lo = N3.frac (120393385095) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G037082E0LogValue.hi = N3.frac (1926294161767) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (120393385095 : Int) * (137438953472 : Int) = (120393385095 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.lo) = N3.frac (120393385095) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1926294161767 : Int) * (2199023255552 : Int) = (1926294161767 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.hi) = N3.frac (1926294161767) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082E0AtanValue.lo = N3.frac (832446333953) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G037082E0AtanValue.hi = N3.frac (416223166977) (274877906944) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((120393385095 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-17045568377 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.lo) - (1 : Rat)) = N3.frac (-17045568377) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (187958440810476208961 : Int) * (-17045568377 : Int) * (10775446545694369816552407040000 : Int) = (-3203858454869279517776465626297 : Int) * 78401692340371445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3203858454869279517776465626297) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (832446333953 : Int) * (538772327284718490827620352 : Int) = (110788663672789840935234375 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.lo) = N3.frac (110788663672789840935234375) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3203858454869279517776465626297 : Int) * 538772327284718490827620352 + (110788663672789840935234375 : Int) * 10775446545694369816552407040000) * (10775446545694369816552407040000 : Int) = (-988085181413482699071778126297 : Int) * 10775446545694369816552407040000 * 538772327284718490827620352 := rfl
  have hBridge57 : ((q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.lo)) = N3.frac (-988085181413482699071778126297) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1926294161767 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-272729093785 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.hi) - (1 : Rat)) = N3.frac (-272729093785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (187958440810476208961 : Int) * (-272729093785 : Int) * (34481428946221983412967702528000 : Int) = (-10252347046296547480847165281477 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.hi) - (1 : Rat))) = N3.frac (-10252347046296547480847165281477) (34481428946221983412967702528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (416223166977 : Int) * (269386163642359245413810176 : Int) = (55394331836461464495234375 : Int) * 15680338468074289 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.hi) = N3.frac (55394331836461464495234375) (269386163642359245413810176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34481428946221983412967702528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10252347046296547480847165281477 : Int) * 269386163642359245413810176 + (55394331836461464495234375 : Int) * 34481428946221983412967702528000) * (34481428946221983412967702528000 : Int) = (-3161872571229480025457165281477 : Int) * 34481428946221983412967702528000 * 269386163642359245413810176 := rfl
  have hBridge77 : ((q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.hi)) = N3.frac (-3161872571229480025457165281477) (34481428946221983412967702528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10775446545694369816552407040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-100822842153 : Int) * 10775446545694369816552407040000 ≤ (-988085181413482699071778126297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7349926825446169738600175894528 rfl
  have hInt80 : (-988085181413482699071778126297 : Int) * 1099511627776 < ((-100822842153 : Int)+1) * 10775446545694369816552407040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3425519720248200077952231145471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.lo))) = N3.frac (-100822842153) 1099511627776 := root129_rdn_cert (-100822842153 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34481428946221983412967702528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-100822841855 : Int)-1) * 34481428946221983412967702528000 < (-3161872571229480025457165281477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027673887812094416745920462847 rfl
  have hInt84 : (-3161872571229480025457165281477 : Int) * 1099511627776 ≤ (-100822841855 : Int) * 34481428946221983412967702528000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33453755058409888996221782065152 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.hi))) = N3.frac (-100822841855) 1099511627776 := root129_rup_cert (-100822841855 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082E0.g.lo = N3.frac (-100822842153) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-100822842153 : Int) * 1099511627776 = (-100822842153 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.lo))) = q11EdgeS001G037082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082E0.g.hi = N3.frac (-100822841855) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-100822841855 : Int) * 1099511627776 = (-100822841855 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082E0AtanValue.hi))) = q11EdgeS001G037082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082E0.l.lo = N3.frac (120393385095) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (120393385095 : Int) * 137438953472 = (120393385095 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.lo) = q11EdgeS001G037082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082E0.l.hi = N3.frac (1926294161767) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1926294161767 : Int) * 2199023255552 = (1926294161767 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082E0LogValue.hi) = q11EdgeS001G037082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082E0.a.lo = N3.frac (832446333953) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (832446333953 : Int) * 549755813888 = (832446333953 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G037082E0AtanValue.lo = q11EdgeS001G037082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082E0.a.hi = N3.frac (416223166977) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (416223166977 : Int) * 274877906944 = (416223166977 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G037082E0AtanValue.hi = q11EdgeS001G037082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082E0_exact : edge (q11EdgeS001G037082X) q11EdgeS001G037082Y = q11EdgeS001G037082E0 := by
  rw [q11EdgeS001G037082E0U_exact]
  exact q11EdgeS001G037082E0AtU_exact

end Li2Lean.P0.Q11Data
end
