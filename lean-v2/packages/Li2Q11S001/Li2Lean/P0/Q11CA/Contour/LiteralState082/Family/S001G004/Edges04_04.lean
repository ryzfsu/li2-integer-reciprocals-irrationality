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
def q11EdgeS001G004082P04U : Rat := ((517297035926864016611 : Rat) / 312864323564914445000)
def q11EdgeS001G004082P04LogArgument : Rat := ((268193270005834191461355252058276083925321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082P04AtanArgument : Rat := ((517297035926864016611 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082P04U_exact : q11EdgeS001G004082X - pinnedEdge 4 = q11EdgeS001G004082P04U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 32 - (24 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (517297035926864016611 : Int) * 312864323564914445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G004082X - pinnedEdge 4) = N3.frac (517297035926864016611) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082P04U = N3.frac (517297035926864016611) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (517297035926864016611 : Int) * 312864323564914445000 = (517297035926864016611 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X - pinnedEdge 4) = q11EdgeS001G004082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082P04LogArgument_exact : q11EdgeS001G004082P04U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082P04LogArgument := by
  have hBridge1 : q11EdgeS001G004082P04U = N3.frac (517297035926864016611) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (517297035926864016611 : Int) * (517297035926864016611 : Int) * (97884084959731480094819800169658025000000 : Int) = (267596223378719241141199002058276083925321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082P04U * q11EdgeS001G004082P04U) = N3.frac (267596223378719241141199002058276083925321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04U ^ 2) = (q11EdgeS001G004082P04U * q11EdgeS001G004082P04U) := pow_two q11EdgeS001G004082P04U
  have hBridge8 : (q11EdgeS001G004082P04U ^ 2) = N3.frac (267596223378719241141199002058276083925321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((267596223378719241141199002058276083925321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (268193270005834191461355252058276083925321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082P04U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (268193270005834191461355252058276083925321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082P04LogArgument = N3.frac (268193270005834191461355252058276083925321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268193270005834191461355252058276083925321 : Int) * 97884084959731480094819800169658025000000 = (268193270005834191461355252058276083925321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082P04U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082P04AtanArgument_exact : q11EdgeS001G004082P04U / q11EdgeS001G004082Y = q11EdgeS001G004082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G004082P04U = N3.frac (517297035926864016611) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (517297035926864016611 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (517297035926864016611 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082P04U / q11EdgeS001G004082Y) = N3.frac (517297035926864016611) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082P04AtanArgument = N3.frac (517297035926864016611) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (517297035926864016611 : Int) * 24434537587500000000 = (517297035926864016611 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082P04U / q11EdgeS001G004082Y) = q11EdgeS001G004082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082P04LogK : Int := 2
def q11EdgeS001G004082P04LogDown : Rat := ((753139846441 : Rat) / 1099511627776)
def q11EdgeS001G004082P04LogUp : Rat := ((376569923221 : Rat) / 549755813888)
def q11EdgeS001G004082P04LogY : Rat := ((-346371781335 : Rat) / 1852651474217)
theorem q11EdgeS001G004082P04LogK_exact : logRed q11EdgeS001G004082P04LogArgument = q11EdgeS001G004082P04LogK := by
  have hBridge1 : q11EdgeS001G004082P04LogArgument = N3.frac (268193270005834191461355252058276083925321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-22992470426621034995458254869921103030919 : Int) * 268193270005834191461355252058276083925321 + (62997226073725243005293272638397484152958 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082P04LogArgument.num = (268193270005834191461355252058276083925321 : Int) ∧ q11EdgeS001G004082P04LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (-22992470426621034995458254869921103030919) (62997226073725243005293272638397484152958) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268193270005834191461355252058276083925321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268193270005834191461355252058276083925321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268193270005834191461355252058276083925321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195768169919462960189639600339316050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268193270005834191461355252058276083925321 : Int) * 1 * (195768169919462960189639600339316050000000 : Int) = (268193270005834191461355252058276083925321 : Int) * 97884084959731480094819800169658025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G004082P04LogArgument / pow2z (1 : Int)) = N3.frac (268193270005834191461355252058276083925321) (195768169919462960189639600339316050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195768169919462960189639600339316050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195768169919462960189639600339316049999999 rfl
  have hInt41 : (4 : Int) * 195768169919462960189639600339316050000000 < (268193270005834191461355252058276083925321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21507130339650733625507354817564051775962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G004082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268193270005834191461355252058276083925321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G004082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G004082P04LogDown_exact : rdn (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK) = q11EdgeS001G004082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogArgument = N3.frac (268193270005834191461355252058276083925321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268193270005834191461355252058276083925321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (268193270005834191461355252058276083925321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK) = N3.frac (268193270005834191461355252058276083925321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391536339838925920379279200678632100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (753139846441 : Int) * 391536339838925920379279200678632100000000 ≤ (268193270005834191461355252058276083925321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 323170521606623712231708665207124233316096 rfl
  have hInt18 : (268193270005834191461355252058276083925321 : Int) * 1099511627776 < ((753139846441 : Int)+1) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68365818232302208147570535471507866683903 rfl
  have hBridge19 : (rdn (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK)) = N3.frac (753139846441) 1099511627776 := root129_rdn_cert (753139846441 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P04LogDown = N3.frac (753139846441) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753139846441 : Int) * 1099511627776 = (753139846441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK)) = q11EdgeS001G004082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P04LogUp_exact : rup (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK) = q11EdgeS001G004082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogArgument = N3.frac (268193270005834191461355252058276083925321) (97884084959731480094819800169658025000000) := rfl
  have hInt10 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (391536339838925920379279200678632100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268193270005834191461355252058276083925321 : Int) * 1 * (391536339838925920379279200678632100000000 : Int) = (268193270005834191461355252058276083925321 : Int) * 97884084959731480094819800169658025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK) = N3.frac (268193270005834191461355252058276083925321) (391536339838925920379279200678632100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (391536339838925920379279200678632100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((753139846442 : Int)-1) * 391536339838925920379279200678632100000000 < (268193270005834191461355252058276083925321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 323170521606623712231708665207124233316095 rfl
  have hInt18 : (268193270005834191461355252058276083925321 : Int) * 1099511627776 ≤ (753139846442 : Int) * 391536339838925920379279200678632100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68365818232302208147570535471507866683904 rfl
  have hBridge19 : (rup (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK)) = N3.frac (753139846442) 1099511627776 := root129_rup_cert (753139846442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G004082P04LogUp = N3.frac (376569923221) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (753139846442 : Int) * 549755813888 = (376569923221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G004082P04LogArgument / pow2z q11EdgeS001G004082P04LogK)) = q11EdgeS001G004082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G004082P04LogY_exact : logCoordinate q11EdgeS001G004082P04LogDown = q11EdgeS001G004082P04LogY := by
  have hBridge1 : q11EdgeS001G004082P04LogDown = N3.frac (753139846441) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((753139846441 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-346371781335 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082P04LogDown - (1 : Rat)) = N3.frac (-346371781335) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((753139846441 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1852651474217 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082P04LogDown + (1 : Rat)) = N3.frac (1852651474217) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-346371781335 : Int) * 1099511627776 * (1852651474217 : Int) = (-346371781335 : Int) * 1099511627776 * (1852651474217 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082P04LogDown - (1 : Rat)) / (q11EdgeS001G004082P04LogDown + (1 : Rat))) = N3.frac (-346371781335) (1852651474217) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082P04LogDown = ((q11EdgeS001G004082P04LogDown - (1 : Rat)) / (q11EdgeS001G004082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082P04LogDown = N3.frac (-346371781335) (1852651474217) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt23 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-346371781335 : Int) * 1852651474217 = (-346371781335 : Int) * 1852651474217 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082P04LogDown = q11EdgeS001G004082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082P04LogH0 : Rat := ((37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348 : Rat) / 36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573)
def q11EdgeS001G004082P04LogH1 : Rat := ((10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037 : Rat) / 32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671)
def q11EdgeS001G004082P04LogH2 : Rat := ((3193440089511779630496531743367620746815500992522582519710386316475800315488 : Rat) / 15567651026725448143673417942230103662524528943407118669231736471286451478065)
def q11EdgeS001G004082P04LogH3 : Rat := ((133212656977545499893495844158519943755026767735831 : Rat) / 907121855430308344913301963726293071390493461287917)
def q11EdgeS001G004082P04LogH4 : Rat := ((38835253032249287062834004 : Rat) / 339799431006923918160545811)
def q11EdgeS001G004082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P04LogP1 : Rat := ((119973410905181054382225 : Rat) / 3432317484918423415763089)
def q11EdgeS001G004082P04LogP2 : Rat := ((14393619324223416342614694487016572876395950625 : Rat) / 11780803317276731752120804723718091836240174821921)
def q11EdgeS001G004082P04LogP3 : Rat := ((1726851605597810376750134096405668557696283058696689125749900977640625 : Rat) / 40435457212273891282268618031766503019544231021836671868134380444899873969)
def q11EdgeS001G004082P04LogP4 : Rat := ((207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625 : Rat) / 138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241)
def q11EdgeS001G004082P04LogP5 : Rat := ((24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625 : Rat) / 476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449)
def q11EdgeS001G004082P04LogP6 : Rat := ((2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625 : Rat) / 1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961)
theorem q11EdgeS001G004082P04LogH6_exact : hsum (q11EdgeS001G004082P04LogY ^ 2) 6 0 = q11EdgeS001G004082P04LogH6 := by
  have hBridge1 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt2 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge6 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge8 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082P04LogH5_exact : hsum (q11EdgeS001G004082P04LogY ^ 2) 5 1 = q11EdgeS001G004082P04LogH5 := by
  have hBridge1 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt2 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge6 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge8 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119973410905181054382225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3432317484918423415763089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH6)) = q11EdgeS001G004082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 5 0 q11EdgeS001G004082P04LogH6 q11EdgeS001G004082P04LogH5 q11EdgeS001G004082P04LogH6_exact hBridge32
theorem q11EdgeS001G004082P04LogH4_exact : hsum (q11EdgeS001G004082P04LogY ^ 2) 4 2 = q11EdgeS001G004082P04LogH4 := by
  have hBridge1 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt2 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge6 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge8 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogH4 = N3.frac (38835253032249287062834004) (339799431006923918160545811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37755492334102657573393979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119973410905181054382225 : Int) * (1 : Int) * (37755492334102657573393979 : Int) = (119973410905181054382225 : Int) * 3432317484918423415763089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH5) = N3.frac (119973410905181054382225) (37755492334102657573393979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37755492334102657573393979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339799431006923918160545811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37755492334102657573393979 + (119973410905181054382225 : Int) * 9) * (339799431006923918160545811 : Int) = (38835253032249287062834004 : Int) * 9 * 37755492334102657573393979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH5)) = N3.frac (38835253032249287062834004) (339799431006923918160545811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339799431006923918160545811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339799431006923918160545811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38835253032249287062834004 : Int) * 339799431006923918160545811 = (38835253032249287062834004 : Int) * 339799431006923918160545811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH5)) = q11EdgeS001G004082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 4 1 q11EdgeS001G004082P04LogH5 q11EdgeS001G004082P04LogH4 q11EdgeS001G004082P04LogH5_exact hBridge32
theorem q11EdgeS001G004082P04LogH3_exact : hsum (q11EdgeS001G004082P04LogY ^ 2) 3 3 = q11EdgeS001G004082P04LogH3 := by
  have hBridge1 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt2 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge6 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge8 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogH3 = N3.frac (133212656977545499893495844158519943755026767735831) (907121855430308344913301963726293071390493461287917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P04LogH4 = N3.frac (38835253032249287062834004) (339799431006923918160545811) := rfl
  have hInt19 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339799431006923918160545811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129588836490044049273328851960899010198641923041131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119973410905181054382225 : Int) * (38835253032249287062834004 : Int) * (129588836490044049273328851960899010198641923041131 : Int) = (517688641071635802880998885374419079483549242100 : Int) * 3432317484918423415763089 * 339799431006923918160545811 := rfl
  have hBridge23 : ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH4) = N3.frac (517688641071635802880998885374419079483549242100) (129588836490044049273328851960899010198641923041131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129588836490044049273328851960899010198641923041131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907121855430308344913301963726293071390493461287917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129588836490044049273328851960899010198641923041131 + (517688641071635802880998885374419079483549242100 : Int) * 7) * (907121855430308344913301963726293071390493461287917 : Int) = (133212656977545499893495844158519943755026767735831 : Int) * 7 * 129588836490044049273328851960899010198641923041131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH4)) = N3.frac (133212656977545499893495844158519943755026767735831) (907121855430308344913301963726293071390493461287917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907121855430308344913301963726293071390493461287917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907121855430308344913301963726293071390493461287917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133212656977545499893495844158519943755026767735831 : Int) * 907121855430308344913301963726293071390493461287917 = (133212656977545499893495844158519943755026767735831 : Int) * 907121855430308344913301963726293071390493461287917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH4)) = q11EdgeS001G004082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 3 2 q11EdgeS001G004082P04LogH4 q11EdgeS001G004082P04LogH3 q11EdgeS001G004082P04LogH4_exact hBridge32
theorem q11EdgeS001G004082P04LogH2_exact : hsum (q11EdgeS001G004082P04LogY ^ 2) 2 4 = q11EdgeS001G004082P04LogH2 := by
  have hBridge1 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt2 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge6 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge8 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogH2 = N3.frac (3193440089511779630496531743367620746815500992522582519710386316475800315488) (15567651026725448143673417942230103662524528943407118669231736471286451478065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P04LogH3 = N3.frac (133212656977545499893495844158519943755026767735831) (907121855430308344913301963726293071390493461287917) := rfl
  have hInt19 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907121855430308344913301963726293071390493461287917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3113530205345089628734683588446020732504905788681423733846347294257290295613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119973410905181054382225 : Int) * (133212656977545499893495844158519943755026767735831 : Int) * (3113530205345089628734683588446020732504905788681423733846347294257290295613 : Int) = (15981976833338000352369630984320002862119040768231757172807804443702003975 : Int) * 3432317484918423415763089 * 907121855430308344913301963726293071390493461287917 := rfl
  have hBridge23 : ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH3) = N3.frac (15981976833338000352369630984320002862119040768231757172807804443702003975) (3113530205345089628734683588446020732504905788681423733846347294257290295613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3113530205345089628734683588446020732504905788681423733846347294257290295613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15567651026725448143673417942230103662524528943407118669231736471286451478065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3113530205345089628734683588446020732504905788681423733846347294257290295613 + (15981976833338000352369630984320002862119040768231757172807804443702003975 : Int) * 5) * (15567651026725448143673417942230103662524528943407118669231736471286451478065 : Int) = (3193440089511779630496531743367620746815500992522582519710386316475800315488 : Int) * 5 * 3113530205345089628734683588446020732504905788681423733846347294257290295613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH3)) = N3.frac (3193440089511779630496531743367620746815500992522582519710386316475800315488) (15567651026725448143673417942230103662524528943407118669231736471286451478065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15567651026725448143673417942230103662524528943407118669231736471286451478065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15567651026725448143673417942230103662524528943407118669231736471286451478065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3193440089511779630496531743367620746815500992522582519710386316475800315488 : Int) * 15567651026725448143673417942230103662524528943407118669231736471286451478065 = (3193440089511779630496531743367620746815500992522582519710386316475800315488 : Int) * 15567651026725448143673417942230103662524528943407118669231736471286451478065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH3)) = q11EdgeS001G004082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 2 3 q11EdgeS001G004082P04LogH3 q11EdgeS001G004082P04LogH2 q11EdgeS001G004082P04LogH3_exact hBridge32
theorem q11EdgeS001G004082P04LogH1_exact : hsum (q11EdgeS001G004082P04LogY ^ 2) 1 5 = q11EdgeS001G004082P04LogH1 := by
  have hBridge1 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt2 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge6 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge8 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogH1 = N3.frac (10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037) (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P04LogH2 = N3.frac (3193440089511779630496531743367620746815500992522582519710386316475800315488) (15567651026725448143673417942230103662524528943407118669231736471286451478065) := rfl
  have hInt19 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15567651026725448143673417942230103662524528943407118669231736471286451478065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10686624163627600432527712399001306680349645123395702581133877973695722599000894150062752372784028557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119973410905181054382225 : Int) * (3193440089511779630496531743367620746815500992522582519710386316475800315488 : Int) * (10686624163627600432527712399001306680349645123395702581133877973695722599000894150062752372784028557 : Int) = (76625580012014980953989715197455892130939919522945979759447897933061662123843215792384627987880160 : Int) * 3432317484918423415763089 * 15567651026725448143673417942230103662524528943407118669231736471286451478065 := rfl
  have hBridge23 : ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH2) = N3.frac (76625580012014980953989715197455892130939919522945979759447897933061662123843215792384627987880160) (10686624163627600432527712399001306680349645123395702581133877973695722599000894150062752372784028557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10686624163627600432527712399001306680349645123395702581133877973695722599000894150062752372784028557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10686624163627600432527712399001306680349645123395702581133877973695722599000894150062752372784028557 + (76625580012014980953989715197455892130939919522945979759447897933061662123843215792384627987880160 : Int) * 3) * (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 : Int) = (10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037 : Int) * 3 * 10686624163627600432527712399001306680349645123395702581133877973695722599000894150062752372784028557 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH2)) = N3.frac (10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037) (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037 : Int) * 32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 = (10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037 : Int) * 32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH2)) = q11EdgeS001G004082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 1 4 q11EdgeS001G004082P04LogH2 q11EdgeS001G004082P04LogH1 q11EdgeS001G004082P04LogH2_exact hBridge32
theorem q11EdgeS001G004082P04LogH0_exact : hsum (q11EdgeS001G004082P04LogY ^ 2) 0 6 = q11EdgeS001G004082P04LogH0 := by
  have hBridge1 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt2 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge6 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge8 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082P04LogH0 = N3.frac (37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348) (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082P04LogH1 = N3.frac (10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037) (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671) := rfl
  have hInt19 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119973410905181054382225 : Int) * (10916500903663645375389681544593674356742464881964540520412221667494907585372423797439906256747669037 : Int) * (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) = (436563282854006275619666904666421543958640396015255658245855285842196681510411739187420477007554965680274669980067598555775 : Int) * 3432317484918423415763089 * 32059872490882801297583137197003920041048935370187107743401633921087167797002682450188257118352085671 := rfl
  have hBridge23 : ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH1) = N3.frac (436563282854006275619666904666421543958640396015255658245855285842196681510411739187420477007554965680274669980067598555775) (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 + (436563282854006275619666904666421543958640396015255658245855285842196681510411739187420477007554965680274669980067598555775 : Int) * 1) * (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) = (37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348 : Int) * 1 * 36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH1)) = N3.frac (37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348) (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348 : Int) * 36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 = (37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348 : Int) * 36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082P04LogY ^ 2) * q11EdgeS001G004082P04LogH1)) = q11EdgeS001G004082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 0 5 q11EdgeS001G004082P04LogH1 q11EdgeS001G004082P04LogH0 q11EdgeS001G004082P04LogH1_exact hBridge32
theorem q11EdgeS001G004082P04LogP0_exact : (q11EdgeS001G004082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P04LogP0 := by
  have hBridge1 : q11EdgeS001G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082P04LogP1_exact : (q11EdgeS001G004082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P04LogP1 := by
  have hBridge1 : q11EdgeS001G004082P04LogP1 = N3.frac (119973410905181054382225) (3432317484918423415763089) := rfl
  have hBridge2 : q11EdgeS001G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt4 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge8 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge10 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119973410905181054382225 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1 * 3432317484918423415763089 := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogP0 * (q11EdgeS001G004082P04LogY ^ 2)) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119973410905181054382225 : Int) * 3432317484918423415763089 = (119973410905181054382225 : Int) * 3432317484918423415763089 := rfl
  have hBridge19 : (q11EdgeS001G004082P04LogP0 * (q11EdgeS001G004082P04LogY ^ 2)) = q11EdgeS001G004082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 0 q11EdgeS001G004082P04LogP0 q11EdgeS001G004082P04LogP1 q11EdgeS001G004082P04LogP0_exact hBridge19
theorem q11EdgeS001G004082P04LogP2_exact : (q11EdgeS001G004082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P04LogP2 := by
  have hBridge1 : q11EdgeS001G004082P04LogP2 = N3.frac (14393619324223416342614694487016572876395950625) (11780803317276731752120804723718091836240174821921) := rfl
  have hBridge2 : q11EdgeS001G004082P04LogP1 = N3.frac (119973410905181054382225) (3432317484918423415763089) := rfl
  have hBridge3 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt4 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge8 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge10 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge9.trans hBridge8
  have hInt11 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11780803317276731752120804723718091836240174821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119973410905181054382225 : Int) * (119973410905181054382225 : Int) * (11780803317276731752120804723718091836240174821921 : Int) = (14393619324223416342614694487016572876395950625 : Int) * 3432317484918423415763089 * 3432317484918423415763089 := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogP1 * (q11EdgeS001G004082P04LogY ^ 2)) = N3.frac (14393619324223416342614694487016572876395950625) (11780803317276731752120804723718091836240174821921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11780803317276731752120804723718091836240174821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11780803317276731752120804723718091836240174821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14393619324223416342614694487016572876395950625 : Int) * 11780803317276731752120804723718091836240174821921 = (14393619324223416342614694487016572876395950625 : Int) * 11780803317276731752120804723718091836240174821921 := rfl
  have hBridge19 : (q11EdgeS001G004082P04LogP1 * (q11EdgeS001G004082P04LogY ^ 2)) = q11EdgeS001G004082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 1 q11EdgeS001G004082P04LogP1 q11EdgeS001G004082P04LogP2 q11EdgeS001G004082P04LogP1_exact hBridge19
theorem q11EdgeS001G004082P04LogP3_exact : (q11EdgeS001G004082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P04LogP3 := by
  have hBridge1 : q11EdgeS001G004082P04LogP3 = N3.frac (1726851605597810376750134096405668557696283058696689125749900977640625) (40435457212273891282268618031766503019544231021836671868134380444899873969) := rfl
  have hBridge2 : q11EdgeS001G004082P04LogP2 = N3.frac (14393619324223416342614694487016572876395950625) (11780803317276731752120804723718091836240174821921) := rfl
  have hBridge3 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt4 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge8 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge10 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge9.trans hBridge8
  have hInt11 : (11780803317276731752120804723718091836240174821921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40435457212273891282268618031766503019544231021836671868134380444899873969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14393619324223416342614694487016572876395950625 : Int) * (119973410905181054382225 : Int) * (40435457212273891282268618031766503019544231021836671868134380444899873969 : Int) = (1726851605597810376750134096405668557696283058696689125749900977640625 : Int) * 11780803317276731752120804723718091836240174821921 * 3432317484918423415763089 := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogP2 * (q11EdgeS001G004082P04LogY ^ 2)) = N3.frac (1726851605597810376750134096405668557696283058696689125749900977640625) (40435457212273891282268618031766503019544231021836671868134380444899873969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40435457212273891282268618031766503019544231021836671868134380444899873969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40435457212273891282268618031766503019544231021836671868134380444899873969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1726851605597810376750134096405668557696283058696689125749900977640625 : Int) * 40435457212273891282268618031766503019544231021836671868134380444899873969 = (1726851605597810376750134096405668557696283058696689125749900977640625 : Int) * 40435457212273891282268618031766503019544231021836671868134380444899873969 := rfl
  have hBridge19 : (q11EdgeS001G004082P04LogP2 * (q11EdgeS001G004082P04LogY ^ 2)) = q11EdgeS001G004082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 2 q11EdgeS001G004082P04LogP2 q11EdgeS001G004082P04LogP3 q11EdgeS001G004082P04LogP2_exact hBridge19
theorem q11EdgeS001G004082P04LogP4_exact : (q11EdgeS001G004082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P04LogP4 := by
  have hBridge1 : q11EdgeS001G004082P04LogP4 = N3.frac (207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625) (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241) := rfl
  have hBridge2 : q11EdgeS001G004082P04LogP3 = N3.frac (1726851605597810376750134096405668557696283058696689125749900977640625) (40435457212273891282268618031766503019544231021836671868134380444899873969) := rfl
  have hBridge3 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt4 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge8 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge10 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge9.trans hBridge8
  have hInt11 : (40435457212273891282268618031766503019544231021836671868134380444899873969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1726851605597810376750134096405668557696283058696689125749900977640625 : Int) * (119973410905181054382225 : Int) * (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 : Int) = (207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625 : Int) * 40435457212273891282268618031766503019544231021836671868134380444899873969 * 3432317484918423415763089 := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogP3 * (q11EdgeS001G004082P04LogY ^ 2)) = N3.frac (207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625) (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625 : Int) * 138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 = (207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625 : Int) * 138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 := rfl
  have hBridge19 : (q11EdgeS001G004082P04LogP3 * (q11EdgeS001G004082P04LogY ^ 2)) = q11EdgeS001G004082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 3 q11EdgeS001G004082P04LogP3 q11EdgeS001G004082P04LogP4 q11EdgeS001G004082P04LogP3_exact hBridge19
theorem q11EdgeS001G004082P04LogP5_exact : (q11EdgeS001G004082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P04LogP5 := by
  have hBridge1 : q11EdgeS001G004082P04LogP5 = N3.frac (24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625) (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449) := rfl
  have hBridge2 : q11EdgeS001G004082P04LogP4 = N3.frac (207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625) (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241) := rfl
  have hBridge3 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt4 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge8 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge10 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge9.trans hBridge8
  have hInt11 : (138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (207176277250657756548762457371503347475745504505909925545009148716855444207377271897437890625 : Int) * (119973410905181054382225 : Int) * (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 : Int) = (24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625 : Int) * 138787326800358447175684576610406580264281105498645488066673739918126267519492131818996784062130241 * 3432317484918423415763089 := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogP4 * (q11EdgeS001G004082P04LogY ^ 2)) = N3.frac (24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625) (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625 : Int) * 476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 = (24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625 : Int) * 476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 := rfl
  have hBridge19 : (q11EdgeS001G004082P04LogP4 * (q11EdgeS001G004082P04LogY ^ 2)) = q11EdgeS001G004082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 4 q11EdgeS001G004082P04LogP4 q11EdgeS001G004082P04LogP5 q11EdgeS001G004082P04LogP4_exact hBridge19
theorem q11EdgeS001G004082P04LogP6_exact : (q11EdgeS001G004082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P04LogP6 := by
  have hBridge1 : q11EdgeS001G004082P04LogP6 = N3.frac (2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625) (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961) := rfl
  have hBridge2 : q11EdgeS001G004082P04LogP5 = N3.frac (24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625) (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449) := rfl
  have hBridge3 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hInt4 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge8 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge10 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge9.trans hBridge8
  have hInt11 : (476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24855644640398876880839426129055757979098280369190801113818977146422599085230878887604819715420468736472416494140625 : Int) * (119973410905181054382225 : Int) * (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 : Int) = (2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625 : Int) * 476362168461957606452805902668984022699946082959700649368288906783045647276551499379613983402237088139419309067179918474449 * 3432317484918423415763089 := rfl
  have hBridge15 : (q11EdgeS001G004082P04LogP5 * (q11EdgeS001G004082P04LogY ^ 2)) = N3.frac (2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625) (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625 : Int) * 1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 = (2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625 : Int) * 1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 := rfl
  have hBridge19 : (q11EdgeS001G004082P04LogP5 * (q11EdgeS001G004082P04LogY ^ 2)) = q11EdgeS001G004082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04LogY ^ 2) 5 q11EdgeS001G004082P04LogP5 q11EdgeS001G004082P04LogP6 q11EdgeS001G004082P04LogP5_exact hBridge19
def q11EdgeS001G004082P04LogPositive : QI := ⟨((69264003315 : Rat) / 68719476736), ((277056013649 : Rat) / 274877906944)⟩
theorem q11EdgeS001G004082P04LogPositive_exact : logPos q11EdgeS001G004082P04LogArgument q11EdgeS001G004082P04LogK = q11EdgeS001G004082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082P04LogArgument q11EdgeS001G004082P04LogK q11EdgeS001G004082P04LogDown q11EdgeS001G004082P04LogUp q11EdgeS001G004082P04LogY q11EdgeS001G004082P04LogH0 q11EdgeS001G004082P04LogP6 q11EdgeS001G004082P04LogPositive
    q11EdgeS001G004082P04LogDown_exact q11EdgeS001G004082P04LogUp_exact q11EdgeS001G004082P04LogY_exact q11EdgeS001G004082P04LogH0_exact q11EdgeS001G004082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P04LogDown = N3.frac (753139846441) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082P04LogUp = N3.frac (376569923221) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082P04LogY = N3.frac (-346371781335) (1852651474217) := rfl
  have hBridge7 : q11EdgeS001G004082P04LogH0 = N3.frac (37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348) (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573) := rfl
  have hBridge8 : q11EdgeS001G004082P04LogP6 = N3.frac (2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625) (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (753139846441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 753139846440 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1852651474217 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1852651474216 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-346371781335 : Int) * 1 < (0 : Int) * 1852651474217 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346371781334 rfl
  have hBridge16 : q11EdgeS001G004082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082P04LogY) = N3.frac (346371781335) (1852651474217) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-346371781335) (1852651474217))
  have hInt18 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-346371781335 : Int) * (37116450254424741972485721410178191291854488783912205659604101108136711521804877191417697198979810752415561468152921321088348 : Int) * (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 : Int) = (-12856090991457011842707620882695968317528024155699448564565941151696760232516574007082259552854276995015364679898315230169472597672384580 : Int) * 1852651474217 * 36679886971570735696866054505511769747895848387896950001358245822294514840294465452230276721972255786735286798172853722532573 := rfl
  have hBridge22 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0) = N3.frac (-12856090991457011842707620882695968317528024155699448564565941151696760232516574007082259552854276995015364679898315230169472597672384580) (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12856090991457011842707620882695968317528024155699448564565941151696760232516574007082259552854276995015364679898315230169472597672384580 : Int) * (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 : Int) = (-25712181982914023685415241765391936635056048311398897129131882303393520465033148014164519105708553990030729359796630460338945195344769160 : Int) * 1 * 67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) = N3.frac (-25712181982914023685415241765391936635056048311398897129131882303393520465033148014164519105708553990030729359796630460338945195344769160) (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3029133699749748766339979374749025242205913101685030574902438650979561182772703119438497515110830620934348530605752404052549656401253806460336752359899141926537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (346371781335 : Int) * (2982016467755735642510624743236844228919810105495307837989139504393378167648208286623057673875074146412019337523034667672615156191650390625 : Int) * (3029133699749748766339979374749025242205913101685030574902438650979561182772703119438497515110830620934348530605752404052549656401253806460336752359899141926537 : Int) = (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375 : Int) * 1852651474217 * 1635026199965632651393900053862234927041548950570189356958732304184870269217504355607847625820596025462304084227572540055187096247806297632083812961 := rfl
  have hBridge32 : ((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) = N3.frac (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375) (3029133699749748766339979374749025242205913101685030574902438650979561182772703119438497515110830620934348530605752404052549656401253806460336752359899141926537) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1852651474217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-346371781335 : Int) * (-346371781335 : Int) * (3432317484918423415763089 : Int) = (119973410905181054382225 : Int) * 1852651474217 * 1852651474217 := rfl
  have hBridge37 : (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) = N3.frac (119973410905181054382225) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082P04LogY ^ 2) = (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogY) := pow_two q11EdgeS001G004082P04LogY
  have hBridge39 : (q11EdgeS001G004082P04LogY ^ 2) = N3.frac (119973410905181054382225) (3432317484918423415763089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3432317484918423415763089 - (119973410905181054382225 : Int) * 1) * (3432317484918423415763089 : Int) = (3312344074013242361380864 : Int) * 1 * 3432317484918423415763089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2)) = N3.frac (3312344074013242361380864) (3432317484918423415763089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3029133699749748766339979374749025242205913101685030574902438650979561182772703119438497515110830620934348530605752404052549656401253806460336752359899141926537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3432317484918423415763089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2923253196665854907924321162376455093894177190562032437453230706362711893399430168074547525618912438042865571750149617511887747906737216949627433665521476698112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3312344074013242361380864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375 : Int) * 3432317484918423415763089 * (2923253196665854907924321162376455093894177190562032437453230706362711893399430168074547525618912438042865571750149617511887747906737216949627433665521476698112 : Int) = (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375 : Int) * 3029133699749748766339979374749025242205913101685030574902438650979561182772703119438497515110830620934348530605752404052549656401253806460336752359899141926537 * (3312344074013242361380864 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))) = N3.frac (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375) (2923253196665854907924321162376455093894177190562032437453230706362711893399430168074547525618912438042865571750149617511887747906737216949627433665521476698112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2923253196665854907924321162376455093894177190562032437453230706362711893399430168074547525618912438042865571750149617511887747906737216949627433665521476698112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375 : Int) * (1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 : Int) = (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375 : Int) * 1 * 2923253196665854907924321162376455093894177190562032437453230706362711893399430168074547525618912438042865571750149617511887747906737216949627433665521476698112 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2)))) = N3.frac (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375) (1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G004082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G004082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G004082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G004082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((376569923221 : Int) * 1099511627776 - (753139846441 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G004082P04LogUp - q11EdgeS001G004082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (753139846441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (753139846441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (753139846441 : Int) = (1 : Int) * 1099511627776 * (753139846441 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082P04LogUp - q11EdgeS001G004082P04LogDown) / q11EdgeS001G004082P04LogDown) = N3.frac (1) (753139846441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25712181982914023685415241765391936635056048311398897129131882303393520465033148014164519105708553990030729359796630460338945195344769160 : Int) * 1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 - (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375 : Int) * 67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341) * (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) = (-42583796890059912210622675351910532678254295288497232260177778974778136838388118888479448994231675310532064529901423121311842943247709105250862842762485677473995 : Int) * 67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 * 1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) = N3.frac (-42583796890059912210622675351910532678254295288497232260177778974778136838388118888479448994231675310532064529901423121311842943247709105250862842762485677473995) (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42583796890059912210622675351910532678254295288497232260177778974778136838388118888479448994231675310532064529901423121311842943247709105250862842762485677473995 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312) * (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 : Int) = (54090998593562844105409943729676802503287223496024674282232294043250188690962685095520174472526208259686143636177217848073636943390025257346725370937098470369911890338810495929 : Int) * 112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) + ((q11EdgeS001G004082P04LogK : Rat) * L2.lo)) = N3.frac (54090998593562844105409943729676802503287223496024674282232294043250188690962685095520174472526208259686143636177217848073636943390025257346725370937098470369911890338810495929) (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25712181982914023685415241765391936635056048311398897129131882303393520465033148014164519105708553990030729359796630460338945195344769160 : Int) * 1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 + (1032886355906858744159755843978672729374869149110344048328485834520553454506608171858736738184550924347935736792320124436723450248021200454329833984375 : Int) * 67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341) * (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) = (-42583796730995413400966428751308132705538694964767383297184795532191318322222886894461790527986217630111222180319319655294543779992297767055597972795691243880245 : Int) * 67955046671993455056894162706420655175483905949611207280294294275023014324424325734460397759523757919068138240169235191039867639252170341 * 1461626598332927453962160581188227546947088595281016218726615353181355946699715084037273762809456219021432785875074808755943873953368608474813716832760738349056 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) = N3.frac (-42583796730995413400966428751308132705538694964767383297184795532191318322222886894461790527986217630111222180319319655294543779992297767055597972795691243880245) (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (753139846441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42583796730995413400966428751308132705538694964767383297184795532191318322222886894461790527986217630111222180319319655294543779992297767055597972795691243880245 : Int) * 753139846441 + (1 : Int) * 112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312) * (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) = (-42583796730845978673002593600667284706482116628410213880466500513089140479449575469862370617301362032756057399367041297003531244363063312659306492469743765897013 : Int) * 112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 * 753139846441 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) + ((q11EdgeS001G004082P04LogUp - q11EdgeS001G004082P04LogDown) / q11EdgeS001G004082P04LogDown)) = N3.frac (-42583796730845978673002593600667284706482116628410213880466500513089140479449575469862370617301362032756057399367041297003531244363063312659306492469743765897013) (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42583796730845978673002593600667284706482116628410213880466500513089140479449575469862370617301362032756057399367041297003531244363063312659306492469743765897013 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312) * (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 : Int) = (54090998669481963719937251358015863667991713866579600878845763217331167492986783579085985244812656452624827761127168105392902474886744290177903896328467659289982210655242091591 : Int) * 112545248071635413955086364751493521114925821836638248841949382194964407895878061470870079736328128864650324512380760274207678294409382852560656196122576852877312 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) + ((q11EdgeS001G004082P04LogUp - q11EdgeS001G004082P04LogDown) / q11EdgeS001G004082P04LogDown)) + ((q11EdgeS001G004082P04LogK : Rat) * L2.hi)) = N3.frac (54090998669481963719937251358015863667991713866579600878845763217331167492986783579085985244812656452624827761127168105392902474886744290177903896328467659289982210655242091591) (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1108224053040 : Int) * 53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 ≤ (54090998593562844105409943729676802503287223496024674282232294043250188690962685095520174472526208259686143636177217848073636943390025257346725370937098470369911890338810495929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6958496664655722266985880893175846208475763915522746999886479473875551521926273282284720371625657450954324009859420452599014073724845948947817266791821160122736526488611323904 rfl
  have hInt115 : (54090998593562844105409943729676802503287223496024674282232294043250188690962685095520174472526208259686143636177217848073636943390025257346725370937098470369911890338810495929 : Int) * 1099511627776 < ((1108224053040 : Int)+1) * 53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46707259595088642450061984379104618495525577826343483412572599407848046908649126817884499473348921818764954570034054257010817876658046112553044948308742295877263473511388676095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) + ((q11EdgeS001G004082P04LogK : Rat) * L2.lo))) = N3.frac (1108224053040) 1099511627776 := root129_rdn_cert (1108224053040 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1108224054596 : Int)-1) * 53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 < (54090998669481963719937251358015863667991713866579600878845763217331167492986783579085985244812656452624827761127168105392902474886744290177903896328467659289982210655242091591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30662299451938254495338550944913876831754117972205676306194129846546959221556904577016183399661184220686114230841949670037672619857176572626757156295028527628163672571291631615 rfl
  have hInt119 : (54090998669481963719937251358015863667991713866579600878845763217331167492986783579085985244812656452624827761127168105392902474886744290177903896328467659289982210655242091591 : Int) * 1099511627776 ≤ (1108224054596 : Int) * 53665756259744364717047865272280464704001341741866230412459078881723598430575400100169219844974579269719278579893474709609831950382892061500862215100563456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23003456807806110221709314327366587872247223769660554106264949035176639209018495523153036445313395049033164349051525039572159330525715488874105058805534928371836327428708368384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) + ((q11EdgeS001G004082P04LogUp - q11EdgeS001G004082P04LogDown) / q11EdgeS001G004082P04LogDown)) + ((q11EdgeS001G004082P04LogK : Rat) * L2.hi))) = N3.frac (1108224054596) 1099511627776 := root129_rup_cert (1108224054596 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082P04LogPositive.lo = N3.frac (69264003315) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G004082P04LogPositive.hi = N3.frac (277056013649) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1108224053040 : Int) * 68719476736 = (69264003315 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) + ((q11EdgeS001G004082P04LogK : Rat) * L2.lo))) = q11EdgeS001G004082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1108224054596 : Int) * 274877906944 = (277056013649 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082P04LogY * q11EdgeS001G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082P04LogY) * q11EdgeS001G004082P04LogP6) / ((1 : Rat) - (q11EdgeS001G004082P04LogY ^ 2))))) + ((q11EdgeS001G004082P04LogUp - q11EdgeS001G004082P04LogDown) / q11EdgeS001G004082P04LogDown)) + ((q11EdgeS001G004082P04LogK : Rat) * L2.hi))) = q11EdgeS001G004082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082P04LogValue : QI := ⟨((69264003315 : Rat) / 68719476736), ((277056013649 : Rat) / 274877906944)⟩
theorem q11EdgeS001G004082P04LogValue_exact : logI q11EdgeS001G004082P04LogArgument = q11EdgeS001G004082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082P04LogArgument q11EdgeS001G004082P04LogK q11EdgeS001G004082P04LogPositive q11EdgeS001G004082P04LogValue q11EdgeS001G004082P04LogK_exact q11EdgeS001G004082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P04LogArgument = N3.frac (268193270005834191461355252058276083925321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (268193270005834191461355252058276083925321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268193270005834191461355252058276083925320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P04LogPositive.lo = N3.frac (69264003315) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G004082P04LogPositive.hi = N3.frac (277056013649) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G004082P04LogValue.lo = N3.frac (69264003315) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G004082P04LogValue.hi = N3.frac (277056013649) (274877906944) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69264003315 : Int) * 68719476736 = (69264003315 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G004082P04LogPositive.lo = q11EdgeS001G004082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277056013649 : Int) * 274877906944 = (277056013649 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G004082P04LogPositive.hi = q11EdgeS001G004082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082P04AtanMagnitude : Rat := ((517297035926864016611 : Rat) / 24434537587500000000)
def q11EdgeS001G004082P04AtanReduced : Rat := ((24434537587500000000 : Rat) / 517297035926864016611)
def q11EdgeS001G004082P04AtanRatio : Rat := ((24434537587500000000 : Rat) / 517297035926864016611)
def q11EdgeS001G004082P04AtanDown : Rat := ((25967728723 : Rat) / 549755813888)
def q11EdgeS001G004082P04AtanUp : Rat := ((51935457447 : Rat) / 1099511627776)
def q11EdgeS001G004082P04AtanIndex : Nat := 0
theorem q11EdgeS001G004082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082P04AtanArgument = q11EdgeS001G004082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082P04AtanArgument = N3.frac (517297035926864016611) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (517297035926864016611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517297035926864016611 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082P04AtanMagnitude = N3.frac (517297035926864016611) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517297035926864016611 : Int) * 24434537587500000000 = (517297035926864016611 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082P04AtanArgument = q11EdgeS001G004082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082P04AtanMagnitude = q11EdgeS001G004082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G004082P04AtanMagnitude = N3.frac (517297035926864016611) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (517297035926864016611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492862498339364016610 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (517297035926864016611 : Int) = (24434537587500000000 : Int) * 1 * (517297035926864016611 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082P04AtanMagnitude) = N3.frac (24434537587500000000) (517297035926864016611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082P04AtanReduced = N3.frac (24434537587500000000) (517297035926864016611) := rfl
  have hInt14 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 517297035926864016611 = (24434537587500000000 : Int) * 517297035926864016611 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082P04AtanMagnitude) = q11EdgeS001G004082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082P04AtanIndex_exact : atIdx q11EdgeS001G004082P04AtanReduced = q11EdgeS001G004082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G004082P04AtanReduced = N3.frac (24434537587500000000) (517297035926864016611) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (517297035926864016611 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517297035926864016610 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24434537587500000000 : Int) * 8 < (1 : Int) * 517297035926864016611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321820735226864016610 rfl
  have hBridge13 : q11EdgeS001G004082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G004082P04AtanIndex]
theorem q11EdgeS001G004082P04AtanRatio_exact : (q11EdgeS001G004082P04AtanReduced - (q11EdgeS001G004082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082P04AtanReduced * ((q11EdgeS001G004082P04AtanIndex : Rat) / 4)) = q11EdgeS001G004082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G004082P04AtanReduced = N3.frac (24434537587500000000) (517297035926864016611) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G004082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G004082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G004082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 1 - (0 : Int) * 517297035926864016611) * (517297035926864016611 : Int) = (24434537587500000000 : Int) * 517297035926864016611 * 1 := rfl
  have hBridge16 : (q11EdgeS001G004082P04AtanReduced - ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (24434537587500000000) (517297035926864016611) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 517297035926864016611 * 1 := rfl
  have hBridge22 : (q11EdgeS001G004082P04AtanReduced * ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082P04AtanReduced * ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24434537587500000000 : Int) * 1 * (517297035926864016611 : Int) = (24434537587500000000 : Int) * 517297035926864016611 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P04AtanReduced - ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P04AtanReduced * ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24434537587500000000) (517297035926864016611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082P04AtanRatio = N3.frac (24434537587500000000) (517297035926864016611) := rfl
  have hInt35 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (517297035926864016611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24434537587500000000 : Int) * 517297035926864016611 = (24434537587500000000 : Int) * 517297035926864016611 := rfl
  have hBridge38 : ((q11EdgeS001G004082P04AtanReduced - ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082P04AtanReduced * ((q11EdgeS001G004082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082P04AtanDown_exact : rdn q11EdgeS001G004082P04AtanRatio = q11EdgeS001G004082P04AtanDown := by
  have hBridge1 : q11EdgeS001G004082P04AtanRatio = N3.frac (24434537587500000000) (517297035926864016611) := rfl
  have hInt2 : 0 < (517297035926864016611 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (51935457446 : Int) * 517297035926864016611 ≤ (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464401727470772364494 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 < ((51935457446 : Int)+1) * 517297035926864016611 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52895308456091652116 rfl
  have hBridge5 : (rdn q11EdgeS001G004082P04AtanRatio) = N3.frac (51935457446) 1099511627776 := root129_rdn_cert (51935457446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51935457446 : Int) * 549755813888 = (25967728723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082P04AtanRatio) = q11EdgeS001G004082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082P04AtanUp_exact : rup q11EdgeS001G004082P04AtanRatio = q11EdgeS001G004082P04AtanUp := by
  have hBridge1 : q11EdgeS001G004082P04AtanRatio = N3.frac (24434537587500000000) (517297035926864016611) := rfl
  have hInt2 : 0 < (517297035926864016611 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((51935457447 : Int)-1) * 517297035926864016611 < (24434537587500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464401727470772364493 rfl
  have hInt4 : (24434537587500000000 : Int) * 1099511627776 ≤ (51935457447 : Int) * 517297035926864016611 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52895308456091652117 rfl
  have hBridge5 : (rup q11EdgeS001G004082P04AtanRatio) = N3.frac (51935457447) 1099511627776 := root129_rup_cert (51935457447 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082P04AtanUp = N3.frac (51935457447) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51935457447 : Int) * 1099511627776 = (51935457447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082P04AtanRatio) = q11EdgeS001G004082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082P04AtanH0 : Rat := ((8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G004082P04AtanH1 : Rat := ((9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G004082P04AtanH2 : Rat := ((19101204035505511785031727859659187097117070000603685313554057800537182237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G004082P04AtanH3 : Rat := ((9027377304471301150915398480206151996340197506095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G004082P04AtanH4 : Rat := ((3318477097524948357545423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G004082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082P04AtanP1 : Rat := ((674322935031319210729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G004082P04AtanP2 : Rat := ((454711420709252749202306432190687508711441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G004082P04AtanP3 : Rat := ((306622339804924298304994243616592502344749254396056643932250489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G004082P04AtanP4 : Rat := ((206762476123427049960408712364152243109065722725267197067740818555599887264204296481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G004082P04AtanP5 : Rat := ((139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G004082P04AtanP6 : Rat := ((94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G004082P04AtanH6_exact : hsum (-q11EdgeS001G004082P04AtanDown ^ 2) 6 0 = q11EdgeS001G004082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge8 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (-674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082P04AtanH5_exact : hsum (-q11EdgeS001G004082P04AtanDown ^ 2) 5 1 = q11EdgeS001G004082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge8 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (-674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-674322935031319210729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH6)) = q11EdgeS001G004082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P04AtanDown ^ 2) 5 0 q11EdgeS001G004082P04AtanH6 q11EdgeS001G004082P04AtanH5 q11EdgeS001G004082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dbc5127a6a1a9cc5 : q11EdgeS001G004082P04AtanH4 = N3.frac (3318477097524948357545423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanH4_exact : hsum (-q11EdgeS001G004082P04AtanDown ^ 2) 4 2 = q11EdgeS001G004082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge8 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (-674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P04AtanH4 = N3.frac (3318477097524948357545423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dbc5127a6a1a9cc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-674322935031319210729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-674322935031319210729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH5) = N3.frac (-674322935031319210729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-674322935031319210729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318477097524948357545423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH5)) = N3.frac (3318477097524948357545423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318477097524948357545423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318477097524948357545423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH5)) = q11EdgeS001G004082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P04AtanDown ^ 2) 4 1 q11EdgeS001G004082P04AtanH5 q11EdgeS001G004082P04AtanH4 q11EdgeS001G004082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e6a281db7ab6722 : q11EdgeS001G004082P04AtanH3 = N3.frac (9027377304471301150915398480206151996340197506095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanH3_exact : hsum (-q11EdgeS001G004082P04AtanDown ^ 2) 3 3 = q11EdgeS001G004082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge8 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (-674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P04AtanH3 = N3.frac (9027377304471301150915398480206151996340197506095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e6a281db7ab6722
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P04AtanH4 = N3.frac (3318477097524948357545423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dbc5127a6a1a9cc5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-674322935031319210729 : Int) * (3318477097524948357545423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2237725216237236495700203175121312540126443367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH4) = N3.frac (-2237725216237236495700203175121312540126443367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2237725216237236495700203175121312540126443367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9027377304471301150915398480206151996340197506095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH4)) = N3.frac (9027377304471301150915398480206151996340197506095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9027377304471301150915398480206151996340197506095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9027377304471301150915398480206151996340197506095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH4)) = q11EdgeS001G004082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P04AtanDown ^ 2) 3 2 q11EdgeS001G004082P04AtanH4 q11EdgeS001G004082P04AtanH3 q11EdgeS001G004082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec23cdf018d66455 : q11EdgeS001G004082P04AtanH2 = N3.frac (19101204035505511785031727859659187097117070000603685313554057800537182237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanH2_exact : hsum (-q11EdgeS001G004082P04AtanDown ^ 2) 2 4 = q11EdgeS001G004082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge8 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (-674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P04AtanH2 = N3.frac (19101204035505511785031727859659187097117070000603685313554057800537182237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec23cdf018d66455
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P04AtanH3 = N3.frac (9027377304471301150915398480206151996340197506095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e6a281db7ab6722
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-674322935031319210729 : Int) * (9027377304471301150915398480206151996340197506095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6087367559586206747483078114545491415480814050525243471291869566893255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH3) = N3.frac (-6087367559586206747483078114545491415480814050525243471291869566893255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6087367559586206747483078114545491415480814050525243471291869566893255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19101204035505511785031727859659187097117070000603685313554057800537182237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH3)) = N3.frac (19101204035505511785031727859659187097117070000603685313554057800537182237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19101204035505511785031727859659187097117070000603685313554057800537182237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19101204035505511785031727859659187097117070000603685313554057800537182237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH3)) = q11EdgeS001G004082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P04AtanDown ^ 2) 2 3 q11EdgeS001G004082P04AtanH3 q11EdgeS001G004082P04AtanH2 q11EdgeS001G004082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5f77f476ce20499 : q11EdgeS001G004082P04AtanH1 = N3.frac (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanH1_exact : hsum (-q11EdgeS001G004082P04AtanDown ^ 2) 1 5 = q11EdgeS001G004082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge8 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (-674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P04AtanH1 = N3.frac (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5f77f476ce20499
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P04AtanH2 = N3.frac (19101204035505511785031727859659187097117070000603685313554057800537182237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec23cdf018d66455
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-674322935031319210729 : Int) * (19101204035505511785031727859659187097117070000603685313554057800537182237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-12880379967854155549925306120083052775829758900222976156184118514767079278871775854880478620773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH2) = N3.frac (-12880379967854155549925306120083052775829758900222976156184118514767079278871775854880478620773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-12880379967854155549925306120083052775829758900222976156184118514767079278871775854880478620773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH2)) = N3.frac (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH2)) = q11EdgeS001G004082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P04AtanDown ^ 2) 1 4 q11EdgeS001G004082P04AtanH2 q11EdgeS001G004082P04AtanH1 q11EdgeS001G004082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cbd88634c57b96b : q11EdgeS001G004082P04AtanH0 = N3.frac (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanH0_exact : hsum (-q11EdgeS001G004082P04AtanDown ^ 2) 0 6 = q11EdgeS001G004082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge8 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (-674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082P04AtanH0 = N3.frac (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6cbd88634c57b96b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082P04AtanH1 = N3.frac (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a5f77f476ce20499
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-674322935031319210729 : Int) * (9624092379753439380255739032262075901779341035326081513253320010526888324145502580694030499550107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6489746220527892796555492055841779363943663454029841856010354728136134166923590781008235637618514000091807940827498003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH1) = N3.frac (-6489746220527892796555492055841779363943663454029841856010354728136134166923590781008235637618514000091807940827498003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6489746220527892796555492055841779363943663454029841856010354728136134166923590781008235637618514000091807940827498003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH1)) = N3.frac (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082P04AtanDown ^ 2)) * q11EdgeS001G004082P04AtanH1)) = q11EdgeS001G004082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082P04AtanDown ^ 2) 0 5 q11EdgeS001G004082P04AtanH1 q11EdgeS001G004082P04AtanH0 q11EdgeS001G004082P04AtanH1_exact hBridge33
theorem q11EdgeS001G004082P04AtanP0_exact : (q11EdgeS001G004082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84ff928eb57cc745 : q11EdgeS001G004082P04AtanP1 = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanP1_exact : (q11EdgeS001G004082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G004082P04AtanP1 = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84ff928eb57cc745
  have hBridge2 : q11EdgeS001G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge10 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (674322935031319210729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04AtanP0 * (q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (674322935031319210729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (674322935031319210729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P04AtanP0 * (q11EdgeS001G004082P04AtanDown ^ 2)) = q11EdgeS001G004082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04AtanDown ^ 2) 0 q11EdgeS001G004082P04AtanP0 q11EdgeS001G004082P04AtanP1 q11EdgeS001G004082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f39fce5f26d71b8 : q11EdgeS001G004082P04AtanP2 = N3.frac (454711420709252749202306432190687508711441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanP2_exact : (q11EdgeS001G004082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G004082P04AtanP2 = N3.frac (454711420709252749202306432190687508711441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7f39fce5f26d71b8
  have hBridge2 : q11EdgeS001G004082P04AtanP1 = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_84ff928eb57cc745
  have hBridge3 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge10 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (674322935031319210729 : Int) * (674322935031319210729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (454711420709252749202306432190687508711441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04AtanP1 * (q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (454711420709252749202306432190687508711441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (454711420709252749202306432190687508711441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (454711420709252749202306432190687508711441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P04AtanP1 * (q11EdgeS001G004082P04AtanDown ^ 2)) = q11EdgeS001G004082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04AtanDown ^ 2) 1 q11EdgeS001G004082P04AtanP1 q11EdgeS001G004082P04AtanP2 q11EdgeS001G004082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b7a3e76589ff537 : q11EdgeS001G004082P04AtanP3 = N3.frac (306622339804924298304994243616592502344749254396056643932250489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanP3_exact : (q11EdgeS001G004082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G004082P04AtanP3 = N3.frac (306622339804924298304994243616592502344749254396056643932250489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9b7a3e76589ff537
  have hBridge2 : q11EdgeS001G004082P04AtanP2 = N3.frac (454711420709252749202306432190687508711441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7f39fce5f26d71b8
  have hBridge3 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge10 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (454711420709252749202306432190687508711441 : Int) * (674322935031319210729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (306622339804924298304994243616592502344749254396056643932250489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04AtanP2 * (q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (306622339804924298304994243616592502344749254396056643932250489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (306622339804924298304994243616592502344749254396056643932250489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (306622339804924298304994243616592502344749254396056643932250489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P04AtanP2 * (q11EdgeS001G004082P04AtanDown ^ 2)) = q11EdgeS001G004082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04AtanDown ^ 2) 2 q11EdgeS001G004082P04AtanP2 q11EdgeS001G004082P04AtanP3 q11EdgeS001G004082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a2811a7bd24c371e : q11EdgeS001G004082P04AtanP4 = N3.frac (206762476123427049960408712364152243109065722725267197067740818555599887264204296481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanP4_exact : (q11EdgeS001G004082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G004082P04AtanP4 = N3.frac (206762476123427049960408712364152243109065722725267197067740818555599887264204296481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2811a7bd24c371e
  have hBridge2 : q11EdgeS001G004082P04AtanP3 = N3.frac (306622339804924298304994243616592502344749254396056643932250489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9b7a3e76589ff537
  have hBridge3 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge10 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (306622339804924298304994243616592502344749254396056643932250489 : Int) * (674322935031319210729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (206762476123427049960408712364152243109065722725267197067740818555599887264204296481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04AtanP3 * (q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (206762476123427049960408712364152243109065722725267197067740818555599887264204296481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (206762476123427049960408712364152243109065722725267197067740818555599887264204296481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (206762476123427049960408712364152243109065722725267197067740818555599887264204296481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P04AtanP3 * (q11EdgeS001G004082P04AtanDown ^ 2)) = q11EdgeS001G004082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04AtanDown ^ 2) 3 q11EdgeS001G004082P04AtanP3 q11EdgeS001G004082P04AtanP4 q11EdgeS001G004082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4957e15fa6ca6d22 : q11EdgeS001G004082P04AtanP5 = N3.frac (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanP5_exact : (q11EdgeS001G004082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G004082P04AtanP5 = N3.frac (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4957e15fa6ca6d22
  have hBridge2 : q11EdgeS001G004082P04AtanP4 = N3.frac (206762476123427049960408712364152243109065722725267197067740818555599887264204296481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a2811a7bd24c371e
  have hBridge3 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge10 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (206762476123427049960408712364152243109065722725267197067740818555599887264204296481 : Int) * (674322935031319210729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04AtanP4 * (q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P04AtanP4 * (q11EdgeS001G004082P04AtanDown ^ 2)) = q11EdgeS001G004082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04AtanDown ^ 2) 4 q11EdgeS001G004082P04AtanP4 q11EdgeS001G004082P04AtanP5 q11EdgeS001G004082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cd223fc3b399659d : q11EdgeS001G004082P04AtanP6 = N3.frac (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanP6_exact : (q11EdgeS001G004082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G004082P04AtanP6 = N3.frac (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd223fc3b399659d
  have hBridge2 : q11EdgeS001G004082P04AtanP5 = N3.frac (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4957e15fa6ca6d22
  have hBridge3 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25967728723 : Int) * (25967728723 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (674322935031319210729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082P04AtanDown ^ 2) = (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanDown) := pow_two q11EdgeS001G004082P04AtanDown
  have hBridge10 : (q11EdgeS001G004082P04AtanDown ^ 2) = N3.frac (674322935031319210729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139424679753892388148253879512334780929639155143369242486285710105510322249965147914914349394995632144649 : Int) * (674322935031319210729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082P04AtanP5 * (q11EdgeS001G004082P04AtanDown ^ 2)) = N3.frac (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082P04AtanP5 * (q11EdgeS001G004082P04AtanDown ^ 2)) = q11EdgeS001G004082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082P04AtanDown ^ 2) 5 q11EdgeS001G004082P04AtanP5 q11EdgeS001G004082P04AtanP6 q11EdgeS001G004082P04AtanP5_exact hBridge19
def q11EdgeS001G004082P04AtanSeries : QI := ⟨((890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Rat) / (45045 * 2 ^ 507)), ((890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G004082P04AtanShifted : QI := ⟨((890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Rat) / (45045 * 2 ^ 507)), ((890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G004082P04AtanPositive : QI := ⟨((548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721 : Rat) / (859165191650390625 * 2 ^ 507)), ((548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G004082P04AtanValue : QI := ⟨((1675211942327 : Rat) / 1099511627776), ((1675211942329 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_106535ad16e67e45 : q11EdgeS001G004082P04AtanSeries.lo = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_767a1527c2cd63f6 : q11EdgeS001G004082P04AtanSeries.hi = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanSeries_exact : atser q11EdgeS001G004082P04AtanRatio = q11EdgeS001G004082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082P04AtanRatio q11EdgeS001G004082P04AtanDown q11EdgeS001G004082P04AtanUp q11EdgeS001G004082P04AtanH0 q11EdgeS001G004082P04AtanP6 q11EdgeS001G004082P04AtanSeries
    q11EdgeS001G004082P04AtanDown_exact q11EdgeS001G004082P04AtanUp_exact q11EdgeS001G004082P04AtanH0_exact q11EdgeS001G004082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P04AtanDown = N3.frac (25967728723) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G004082P04AtanUp = N3.frac (51935457447) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082P04AtanH0 = N3.frac (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6cbd88634c57b96b
  have hBridge7 : q11EdgeS001G004082P04AtanP6 = N3.frac (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cd223fc3b399659d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (25967728723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25967728723 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G004082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (25967728723 : Int) * (8731299147891911817318444440552006018050539317164387611228203190597395125880297834406219449045660378505186015189612018157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (226732007671818223397963298536601992650199846291970475084795969300156220939302010734305082436824229949412170691097202295121526423511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanH0) = N3.frac (226732007671818223397963298536601992650199846291970475084795969300156220939302010734305082436824229949412170691097202295121526423511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25967728723 : Int) * (94017259267446463776325266720298183524894892345928512603943582799391962219688184796325530238101786450647860085987828240739121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2441414683937007476269260676003323147444138481527360688850093298131299404267527712439274376422160789012100658313391377235431831141472483 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanP6) = N3.frac (2441414683937007476269260676003323147444138481527360688850093298131299404267527712439274376422160789012100658313391377235431831141472483) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2441414683937007476269260676003323147444138481527360688850093298131299404267527712439274376422160789012100658313391377235431831141472483 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2441414683937007476269260676003323147444138481527360688850093298131299404267527712439274376422160789012100658313391377235431831141472483 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanP6) / (13 : Rat)) = N3.frac (2441414683937007476269260676003323147444138481527360688850093298131299404267527712439274376422160789012100658313391377235431831141472483) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((226732007671818223397963298536601992650199846291970475084795969300156220939302010734305082436824229949412170691097202295121526423511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2441414683937007476269260676003323147444138481527360688850093298131299404267527712439274376422160789012100658313391377235431831141472483 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanH0) - ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanP6) / (13 : Rat))) = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((226732007671818223397963298536601992650199846291970475084795969300156220939302010734305082436824229949412170691097202295121526423511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2441414683937007476269260676003323147444138481527360688850093298131299404267527712439274376422160789012100658313391377235431831141472483 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (890832079174450524469265046509863441819909909755518911445086522216809363147929911355754676159226539238638765600695366045013369786671490160525352154282891387 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanH0) + ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanP6) / (13 : Rat))) = N3.frac (890832079174450524469265046509863441819909909755518911445086522216809363147929911355754676159226539238638765600695366045013369786671490160525352154282891387) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51935457447 : Int) * 549755813888 - (25967728723 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G004082P04AtanUp - q11EdgeS001G004082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((890832079174450524469265046509863441819909909755518911445086522216809363147929911355754676159226539238638765600695366045013369786671490160525352154282891387 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanH0) + ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P04AtanUp - q11EdgeS001G004082P04AtanDown)) = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G004082P04AtanSeries.lo = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_106535ad16e67e45
  have hBridge52 : q11EdgeS001G004082P04AtanSeries.hi = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_767a1527c2cd63f6
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanH0) - ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanP6) / (13 : Rat))) = q11EdgeS001G004082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanH0) + ((q11EdgeS001G004082P04AtanDown * q11EdgeS001G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G004082P04AtanUp - q11EdgeS001G004082P04AtanDown)) = q11EdgeS001G004082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_13cac3bb5d09ee7a : q11EdgeS001G004082P04AtanShifted.lo = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e40efcad0d22a8ca : q11EdgeS001G004082P04AtanShifted.hi = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanShifted_exact : atanS q11EdgeS001G004082P04AtanReduced = q11EdgeS001G004082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082P04AtanReduced q11EdgeS001G004082P04AtanRatio q11EdgeS001G004082P04AtanIndex q11EdgeS001G004082P04AtanSeries q11EdgeS001G004082P04AtanShifted
    q11EdgeS001G004082P04AtanIndex_exact q11EdgeS001G004082P04AtanRatio_exact q11EdgeS001G004082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P04AtanSeries.lo = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_106535ad16e67e45
  have hBridge5 : q11EdgeS001G004082P04AtanSeries.hi = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_767a1527c2cd63f6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G004082P04AtanSeries.lo) = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G004082P04AtanSeries.hi) = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G004082P04AtanShifted.lo = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13cac3bb5d09ee7a
  have hBridge17 : q11EdgeS001G004082P04AtanShifted.hi = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e40efcad0d22a8ca
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G004082P04AtanSeries.lo) = q11EdgeS001G004082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G004082P04AtanSeries.hi) = q11EdgeS001G004082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G004082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e2eb4d6832b5aa24 : q11EdgeS001G004082P04AtanPositive.lo = N3.frac (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1531e7ec91610d1d : q11EdgeS001G004082P04AtanPositive.hi = N3.frac (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082P04AtanPositive_exact : atanP q11EdgeS001G004082P04AtanMagnitude = q11EdgeS001G004082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082P04AtanMagnitude q11EdgeS001G004082P04AtanReduced q11EdgeS001G004082P04AtanShifted q11EdgeS001G004082P04AtanPositive
    q11EdgeS001G004082P04AtanReduced_exact q11EdgeS001G004082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P04AtanMagnitude = N3.frac (517297035926864016611) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (517297035926864016611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492862498339364016610 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082P04AtanShifted.lo = N3.frac (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_13cac3bb5d09ee7a
  have hBridge24 : q11EdgeS001G004082P04AtanShifted.hi = N3.frac (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e40efcad0d22a8ca
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (890832079191615949694971085335862471021085834589801822008605031187811648944600427710141436701013549542898408647679546234510899245695593439880032429139073147 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P04AtanShifted.hi) = N3.frac (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (890832079174450507550261286826401631273933425052489499657206845232199789416783355305849804585259492034467336995121098191155807674869245918982762343878584197 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P04AtanShifted.lo) = N3.frac (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082P04AtanPositive.lo = N3.frac (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2eb4d6832b5aa24
  have hBridge46 : q11EdgeS001G004082P04AtanPositive.hi = N3.frac (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1531e7ec91610d1d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082P04AtanShifted.hi) = q11EdgeS001G004082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082P04AtanShifted.lo) = q11EdgeS001G004082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082P04AtanValue_exact : atanI q11EdgeS001G004082P04AtanArgument = q11EdgeS001G004082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082P04AtanArgument q11EdgeS001G004082P04AtanMagnitude q11EdgeS001G004082P04AtanPositive q11EdgeS001G004082P04AtanValue
    q11EdgeS001G004082P04AtanMagnitude_exact q11EdgeS001G004082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P04AtanArgument = N3.frac (517297035926864016611) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (517297035926864016611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517297035926864016611 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082P04AtanPositive.lo = N3.frac (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e2eb4d6832b5aa24
  have hBridge10 : q11EdgeS001G004082P04AtanPositive.hi = N3.frac (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1531e7ec91610d1d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1675211942327 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 292016861433199623165135390590012519264218546124473762965524666920279598923278912432266593477148829069578881275797365599654721383339475881189962398526545742201263275114496 rfl
  have hInt13 : (548471933998829271710785460631024314000102771134244235460047842921316877525554994347169383551689954001618345806685875217639589243750791333793884195394288165219510979788721 : Int) * 1099511627776 < ((1675211942327 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67968196996199084195079770283032411916442198416565918290029189710312068213070124005030528858838360283110793251853863400858441021712788596561950504948654257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G004082P04AtanPositive.lo) = N3.frac (1675211942327) 1099511627776 := root129_rdn_cert (1675211942327 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1675211942329 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 292017218229464137285781633203871505309070603842399130249517264478005303776661797998491471214682501186961161803623105596984956141540552618342410531194687210190240871350271 rfl
  have hInt17 : (548471933999156676538648728942837232367286240003820037553378632795824365122655690578951561555106876367116886465449826973335439112719811248344814076123400976675348181024847 : Int) * 1099511627776 ≤ (1675211942329 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 67967840199934570074433527669173425871590140698640551006036592152586363359687238438805651121304688165728512724028123403528206263511711859409502372280512789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G004082P04AtanPositive.hi) = N3.frac (1675211942329) 1099511627776 := root129_rup_cert (1675211942329 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082P04AtanValue.lo = N3.frac (1675211942327) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G004082P04AtanValue.hi = N3.frac (1675211942329) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1675211942327 : Int) * 1099511627776 = (1675211942327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082P04AtanPositive.lo) = q11EdgeS001G004082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1675211942329 : Int) * 1099511627776 = (1675211942329 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082P04AtanPositive.hi) = q11EdgeS001G004082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082P04 : EV := ⟨⟨((-96367878097 : Rat) / 137438953472), ((-770943023489 : Rat) / 1099511627776)⟩, ⟨((69264003315 : Rat) / 137438953472), ((277056013649 : Rat) / 549755813888)⟩, ⟨((1675211942327 : Rat) / 1099511627776), ((1675211942329 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G004082P04AtU_exact : edge q11EdgeS001G004082P04U q11EdgeS001G004082Y = q11EdgeS001G004082P04 := by
  refine q11Edge082_exact q11EdgeS001G004082P04U q11EdgeS001G004082Y q11EdgeS001G004082P04LogArgument q11EdgeS001G004082P04AtanArgument q11EdgeS001G004082P04LogValue q11EdgeS001G004082P04AtanValue q11EdgeS001G004082P04
    q11EdgeS001G004082P04LogArgument_exact q11EdgeS001G004082P04AtanArgument_exact q11EdgeS001G004082P04LogValue_exact q11EdgeS001G004082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082P04U = N3.frac (517297035926864016611) (312864323564914445000) := rfl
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
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (517297035926864016611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517297035926864016611 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082P04LogValue.lo = N3.frac (69264003315) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G004082P04LogValue.hi = N3.frac (277056013649) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69264003315 : Int) * (137438953472 : Int) = (69264003315 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.lo) = N3.frac (69264003315) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (277056013649 : Int) * (549755813888 : Int) = (277056013649 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.hi) = N3.frac (277056013649) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082P04AtanValue.lo = N3.frac (1675211942327) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G004082P04AtanValue.hi = N3.frac (1675211942329) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69264003315 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68174950157 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68174950157) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (517297035926864016611 : Int) * (-68174950157 : Int) * (42999745209487029578015703040000 : Int) = (-35266699640677792629771745057927 : Int) * 312864323564914445000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.lo) - (1 : Rat))) = N3.frac (-35266699640677792629771745057927) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (1675211942327 : Int) * (2149987260474351478900785152 : Int) = (255831432323862273225703125 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.lo) = N3.frac (255831432323862273225703125) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42999745209487029578015703040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-35266699640677792629771745057927 : Int) * 2149987260474351478900785152 + (255831432323862273225703125 : Int) * 42999745209487029578015703040000) * (42999745209487029578015703040000 : Int) = (-30150070994200547165257682557927 : Int) * 42999745209487029578015703040000 * 2149987260474351478900785152 := rfl
  have hBridge57 : ((q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.lo)) = N3.frac (-30150070994200547165257682557927) (42999745209487029578015703040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((277056013649 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272699800239 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.hi) - (1 : Rat)) = N3.frac (-272699800239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (517297035926864016611 : Int) * (-272699800239 : Int) * (171998980837948118312062812160000 : Int) = (-141066798361482623543536877770029 : Int) * 312864323564914445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.hi) - (1 : Rat))) = N3.frac (-141066798361482623543536877770029) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (1675211942329 : Int) * (2149987260474351478900785152 : Int) = (255831432324167704945546875 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.hi) = N3.frac (255831432324167704945546875) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171998980837948118312062812160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-141066798361482623543536877770029 : Int) * 2149987260474351478900785152 + (255831432324167704945546875 : Int) * 171998980837948118312062812160000) * (171998980837948118312062812160000 : Int) = (-120600283775549207147893127770029 : Int) * 171998980837948118312062812160000 * 2149987260474351478900785152 := rfl
  have hBridge77 : ((q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.hi)) = N3.frac (-120600283775549207147893127770029) (171998980837948118312062812160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42999745209487029578015703040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-770943024776 : Int) * 42999745209487029578015703040000 ≤ (-30150070994200547165257682557927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3840084752467949927979336859648 rfl
  have hInt80 : (-30150070994200547165257682557927 : Int) * 1099511627776 < ((-770943024776 : Int)+1) * 42999745209487029578015703040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39159660457019079650036366180351 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.lo))) = N3.frac (-770943024776) 1099511627776 := root129_rdn_cert (-770943024776 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171998980837948118312062812160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-770943023489 : Int)-1) * 171998980837948118312062812160000 < (-120600283775549207147893127770029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104664279691752462113802861674495 rfl
  have hInt84 : (-120600283775549207147893127770029 : Int) * 1099511627776 ≤ (-770943023489 : Int) * 171998980837948118312062812160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67334701146195656198259950485504 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.hi))) = N3.frac (-770943023489) 1099511627776 := root129_rup_cert (-770943023489 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082P04.g.lo = N3.frac (-96367878097) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-770943024776 : Int) * 137438953472 = (-96367878097 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.lo))) = q11EdgeS001G004082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082P04.g.hi = N3.frac (-770943023489) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-770943023489 : Int) * 1099511627776 = (-770943023489 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082P04AtanValue.hi))) = q11EdgeS001G004082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082P04.l.lo = N3.frac (69264003315) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69264003315 : Int) * 137438953472 = (69264003315 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.lo) = q11EdgeS001G004082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082P04.l.hi = N3.frac (277056013649) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (277056013649 : Int) * 549755813888 = (277056013649 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082P04LogValue.hi) = q11EdgeS001G004082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082P04.a.lo = N3.frac (1675211942327) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1675211942327 : Int) * 1099511627776 = (1675211942327 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G004082P04AtanValue.lo = q11EdgeS001G004082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082P04.a.hi = N3.frac (1675211942329) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1675211942329 : Int) * 1099511627776 = (1675211942329 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G004082P04AtanValue.hi = q11EdgeS001G004082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082P04_exact : edge (q11EdgeS001G004082X - pinnedEdge 4) q11EdgeS001G004082Y = q11EdgeS001G004082P04 := by
  rw [q11EdgeS001G004082P04U_exact]
  exact q11EdgeS001G004082P04AtU_exact

end Li2Lean.P0.Q11Data
end
