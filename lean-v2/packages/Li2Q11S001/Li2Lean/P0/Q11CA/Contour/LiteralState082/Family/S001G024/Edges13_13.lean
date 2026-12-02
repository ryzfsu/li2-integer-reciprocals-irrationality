/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G024.Coordinates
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
def q11EdgeS001G024082F04U : Rat := ((8646328693313326183429 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082F04LogArgument : Rat := ((74779086141321196996424485953816183354198041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082F04AtanArgument : Rat := ((8646328693313326183429 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082F04U_exact : q11EdgeS001G024082X + frequencyEdge 4 = q11EdgeS001G024082F04U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 2 + (9 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (8646328693313326183429 : Int) * 1253064208311491605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G024082X + frequencyEdge 4) = N3.frac (8646328693313326183429) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082F04U = N3.frac (8646328693313326183429) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8646328693313326183429 : Int) * 1253064208311491605000 = (8646328693313326183429 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X + frequencyEdge 4) = q11EdgeS001G024082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082F04LogArgument_exact : q11EdgeS001G024082F04U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082F04LogArgument := by
  have hBridge1 : q11EdgeS001G024082F04U = N3.frac (8646328693313326183429) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8646328693313326183429 : Int) * (8646328693313326183429 : Int) * (1570169910151305226732974699985476025000000 : Int) = (74758999872813330589198860953816183354198041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082F04U * q11EdgeS001G024082F04U) = N3.frac (74758999872813330589198860953816183354198041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04U ^ 2) = (q11EdgeS001G024082F04U * q11EdgeS001G024082F04U) := pow_two q11EdgeS001G024082F04U
  have hBridge8 : (q11EdgeS001G024082F04U ^ 2) = N3.frac (74758999872813330589198860953816183354198041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt10 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28345206655000000 : Int) * (28345206655000000 : Int) * (62806796406052209069318987999419041 : Int) = (803450740314656289025000000000000 : Int) * 250612841662298321 * 250612841662298321 := rfl
  have hBridge14 : (q11EdgeS001G024082Y * q11EdgeS001G024082Y) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G024082Y ^ 2) = (q11EdgeS001G024082Y * q11EdgeS001G024082Y) := pow_two q11EdgeS001G024082Y
  have hBridge16 : (q11EdgeS001G024082Y ^ 2) = N3.frac (803450740314656289025000000000000) (62806796406052209069318987999419041) := hBridge15.trans hBridge14
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62806796406052209069318987999419041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74758999872813330589198860953816183354198041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (74779086141321196996424485953816183354198041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082F04U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (74779086141321196996424485953816183354198041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082F04LogArgument = N3.frac (74779086141321196996424485953816183354198041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74779086141321196996424485953816183354198041 : Int) * 1570169910151305226732974699985476025000000 = (74779086141321196996424485953816183354198041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082F04U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082F04AtanArgument_exact : q11EdgeS001G024082F04U / q11EdgeS001G024082Y = q11EdgeS001G024082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G024082F04U = N3.frac (8646328693313326183429) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8646328693313326183429 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (8646328693313326183429 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082F04U / q11EdgeS001G024082Y) = N3.frac (8646328693313326183429) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082F04AtanArgument = N3.frac (8646328693313326183429) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8646328693313326183429 : Int) * 141726033275000000000 = (8646328693313326183429 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082F04U / q11EdgeS001G024082Y) = q11EdgeS001G024082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082F04LogK : Int := 6
def q11EdgeS001G024082F04LogDown : Rat := ((818188470751 : Rat) / 1099511627776)
def q11EdgeS001G024082F04LogUp : Rat := ((25568389711 : Rat) / 34359738368)
def q11EdgeS001G024082F04LogY : Rat := ((-281323157025 : Rat) / 1917700098527)
theorem q11EdgeS001G024082F04LogK_exact : logRed q11EdgeS001G024082F04LogArgument = q11EdgeS001G024082F04LogK := by
  have hBridge1 : q11EdgeS001G024082F04LogArgument = N3.frac (74779086141321196996424485953816183354198041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-545364421114308067707860884654496125660439 : Int) * 74779086141321196996424485953816183354198041 + (25972891698700796877054638818285693921005053 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082F04LogArgument.num = (74779086141321196996424485953816183354198041 : Int) ∧ q11EdgeS001G024082F04LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (-545364421114308067707860884654496125660439) (25972891698700796877054638818285693921005053) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74779086141321196996424485953816183354198041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74779086141321196996424485953816183354198041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74779086141321196996424485953816183354198041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50245437124841767255455190399535232800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74779086141321196996424485953816183354198041 : Int) * 1 * (50245437124841767255455190399535232800000000 : Int) = (74779086141321196996424485953816183354198041 : Int) * 1570169910151305226732974699985476025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082F04LogArgument / pow2z (5 : Int)) = N3.frac (74779086141321196996424485953816183354198041) (50245437124841767255455190399535232800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50245437124841767255455190399535232800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50245437124841767255455190399535232799999999 rfl
  have hInt41 : (4 : Int) * 50245437124841767255455190399535232800000000 < (74779086141321196996424485953816183354198041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23355509924596521967452696263307618862594122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G024082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G024082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74779086141321196996424485953816183354198041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G024082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G024082F04LogDown_exact : rdn (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK) = q11EdgeS001G024082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogArgument = N3.frac (74779086141321196996424485953816183354198041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100490874249683534510910380799070465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74779086141321196996424485953816183354198041 : Int) * 1 * (100490874249683534510910380799070465600000000 : Int) = (74779086141321196996424485953816183354198041 : Int) * 1570169910151305226732974699985476025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK) = N3.frac (74779086141321196996424485953816183354198041) (100490874249683534510910380799070465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100490874249683534510910380799070465600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818188470751 : Int) * 100490874249683534510910380799070465600000000 ≤ (74779086141321196996424485953816183354198041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66176437605151412141942067312411957380386816 rfl
  have hInt18 : (74779086141321196996424485953816183354198041 : Int) * 1099511627776 < ((818188470751 : Int)+1) * 100490874249683534510910380799070465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34314436644532122368968313486658508219613183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK)) = N3.frac (818188470751) 1099511627776 := root129_rdn_cert (818188470751 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F04LogDown = N3.frac (818188470751) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818188470751 : Int) * 1099511627776 = (818188470751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK)) = q11EdgeS001G024082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F04LogUp_exact : rup (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK) = q11EdgeS001G024082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G024082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G024082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogArgument = N3.frac (74779086141321196996424485953816183354198041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100490874249683534510910380799070465600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74779086141321196996424485953816183354198041 : Int) * 1 * (100490874249683534510910380799070465600000000 : Int) = (74779086141321196996424485953816183354198041 : Int) * 1570169910151305226732974699985476025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK) = N3.frac (74779086141321196996424485953816183354198041) (100490874249683534510910380799070465600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100490874249683534510910380799070465600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818188470752 : Int)-1) * 100490874249683534510910380799070465600000000 < (74779086141321196996424485953816183354198041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66176437605151412141942067312411957380386815 rfl
  have hInt18 : (74779086141321196996424485953816183354198041 : Int) * 1099511627776 ≤ (818188470752 : Int) * 100490874249683534510910380799070465600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34314436644532122368968313486658508219613184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK)) = N3.frac (818188470752) 1099511627776 := root129_rup_cert (818188470752 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082F04LogUp = N3.frac (25568389711) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818188470752 : Int) * 34359738368 = (25568389711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082F04LogArgument / pow2z q11EdgeS001G024082F04LogK)) = q11EdgeS001G024082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082F04LogY_exact : logCoordinate q11EdgeS001G024082F04LogDown = q11EdgeS001G024082F04LogY := by
  have hBridge1 : q11EdgeS001G024082F04LogDown = N3.frac (818188470751) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818188470751 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281323157025 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082F04LogDown - (1 : Rat)) = N3.frac (-281323157025) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818188470751 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917700098527 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082F04LogDown + (1 : Rat)) = N3.frac (1917700098527) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281323157025 : Int) * 1099511627776 * (1917700098527 : Int) = (-281323157025 : Int) * 1099511627776 * (1917700098527 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082F04LogDown - (1 : Rat)) / (q11EdgeS001G024082F04LogDown + (1 : Rat))) = N3.frac (-281323157025) (1917700098527) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082F04LogDown = ((q11EdgeS001G024082F04LogDown - (1 : Rat)) / (q11EdgeS001G024082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082F04LogDown = N3.frac (-281323157025) (1917700098527) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt23 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281323157025 : Int) * 1917700098527 = (-281323157025 : Int) * 1917700098527 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082F04LogDown = q11EdgeS001G024082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082F04LogH0 : Rat := ((52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348 : Rat) / 51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973)
def q11EdgeS001G024082F04LogH1 : Rat := ((14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037 : Rat) / 42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111)
def q11EdgeS001G024082F04LogH2 : Rat := ((3889662234012753350632651940513480489976174681703328888481377845045335698528 : Rat) / 19148945931223398440805498448749188828145870368675432989304328064140704883265)
def q11EdgeS001G024082F04LogH3 : Rat := ((151303995535673083601784713748106242667804959175351 : Rat) / 1041390202372622555823630097809040384314984379274957)
def q11EdgeS001G024082F04LogH4 : Rat := ((41165594814901735844922644 : Rat) / 364079793121156085249403171)
def q11EdgeS001G024082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F04LogP1 : Rat := ((79142718678512806850625 : Rat) / 3677573667890465507569729)
def q11EdgeS001G024082F04LogP2 : Rat := ((6263569919826219924314594057813547931062890625 : Rat) / 13524548082761331893813377893623901094999797133441)
def q11EdgeS001G024082F04LogP3 : Rat := ((495715952088001539682443937073994484525691994947844439300215087890625 : Rat) / 49737521899281554391702593373374516436742520438118007764426826140625207489)
def q11EdgeS001G024082F04LogP4 : Rat := ((39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625 : Rat) / 182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481)
def q11EdgeS001G024082F04LogP5 : Rat := ((3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625 : Rat) / 672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649)
def q11EdgeS001G024082F04LogP6 : Rat := ((245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625 : Rat) / 2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121)
theorem q11EdgeS001G024082F04LogH6_exact : hsum (q11EdgeS001G024082F04LogY ^ 2) 6 0 = q11EdgeS001G024082F04LogH6 := by
  have hBridge1 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt2 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge6 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge8 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082F04LogH5_exact : hsum (q11EdgeS001G024082F04LogY ^ 2) 5 1 = q11EdgeS001G024082F04LogH5 := by
  have hBridge1 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt2 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge6 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge8 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79142718678512806850625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3677573667890465507569729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH6)) = q11EdgeS001G024082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 5 0 q11EdgeS001G024082F04LogH6 q11EdgeS001G024082F04LogH5 q11EdgeS001G024082F04LogH6_exact hBridge32
theorem q11EdgeS001G024082F04LogH4_exact : hsum (q11EdgeS001G024082F04LogY ^ 2) 4 2 = q11EdgeS001G024082F04LogH4 := by
  have hBridge1 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt2 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge6 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge8 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogH4 = N3.frac (41165594814901735844922644) (364079793121156085249403171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40453310346795120583267019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79142718678512806850625 : Int) * (1 : Int) * (40453310346795120583267019 : Int) = (79142718678512806850625 : Int) * 3677573667890465507569729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH5) = N3.frac (79142718678512806850625) (40453310346795120583267019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40453310346795120583267019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364079793121156085249403171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40453310346795120583267019 + (79142718678512806850625 : Int) * 9) * (364079793121156085249403171 : Int) = (41165594814901735844922644 : Int) * 9 * 40453310346795120583267019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH5)) = N3.frac (41165594814901735844922644) (364079793121156085249403171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364079793121156085249403171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364079793121156085249403171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41165594814901735844922644 : Int) * 364079793121156085249403171 = (41165594814901735844922644 : Int) * 364079793121156085249403171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH5)) = q11EdgeS001G024082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 4 1 q11EdgeS001G024082F04LogH5 q11EdgeS001G024082F04LogH4 q11EdgeS001G024082F04LogH5_exact hBridge32
theorem q11EdgeS001G024082F04LogH3_exact : hsum (q11EdgeS001G024082F04LogY ^ 2) 3 3 = q11EdgeS001G024082F04LogH3 := by
  have hBridge1 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt2 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge6 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge8 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogH3 = N3.frac (151303995535673083601784713748106242667804959175351) (1041390202372622555823630097809040384314984379274957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F04LogH4 = N3.frac (41165594814901735844922644) (364079793121156085249403171) := rfl
  have hInt19 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364079793121156085249403171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (148770028910374650831947156829862912044997768467851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79142718678512806850625 : Int) * (41165594814901735844922644 : Int) * (148770028910374650831947156829862912044997768467851 : Int) = (361995232185490395691079559749047231829598672500 : Int) * 3677573667890465507569729 * 364079793121156085249403171 := rfl
  have hBridge23 : ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH4) = N3.frac (361995232185490395691079559749047231829598672500) (148770028910374650831947156829862912044997768467851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (148770028910374650831947156829862912044997768467851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1041390202372622555823630097809040384314984379274957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 148770028910374650831947156829862912044997768467851 + (361995232185490395691079559749047231829598672500 : Int) * 7) * (1041390202372622555823630097809040384314984379274957 : Int) = (151303995535673083601784713748106242667804959175351 : Int) * 7 * 148770028910374650831947156829862912044997768467851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH4)) = N3.frac (151303995535673083601784713748106242667804959175351) (1041390202372622555823630097809040384314984379274957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1041390202372622555823630097809040384314984379274957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1041390202372622555823630097809040384314984379274957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151303995535673083601784713748106242667804959175351 : Int) * 1041390202372622555823630097809040384314984379274957 = (151303995535673083601784713748106242667804959175351 : Int) * 1041390202372622555823630097809040384314984379274957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH4)) = q11EdgeS001G024082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 3 2 q11EdgeS001G024082F04LogH4 q11EdgeS001G024082F04LogH3 q11EdgeS001G024082F04LogH4_exact hBridge32
theorem q11EdgeS001G024082F04LogH2_exact : hsum (q11EdgeS001G024082F04LogY ^ 2) 2 4 = q11EdgeS001G024082F04LogH2 := by
  have hBridge1 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt2 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge6 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge8 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogH2 = N3.frac (3889662234012753350632651940513480489976174681703328888481377845045335698528) (19148945931223398440805498448749188828145870368675432989304328064140704883265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F04LogH3 = N3.frac (151303995535673083601784713748106242667804959175351) (1041390202372622555823630097809040384314984379274957) := rfl
  have hInt19 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1041390202372622555823630097809040384314984379274957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3829789186244679688161099689749837765629174073735086597860865612828140976653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79142718678512806850625 : Int) * (151303995535673083601784713748106242667804959175351 : Int) * (3829789186244679688161099689749837765629174073735086597860865612828140976653 : Int) = (11974609553614732494310450152728544869400121593648458124102446443438944375 : Int) * 3677573667890465507569729 * 1041390202372622555823630097809040384314984379274957 := rfl
  have hBridge23 : ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH3) = N3.frac (11974609553614732494310450152728544869400121593648458124102446443438944375) (3829789186244679688161099689749837765629174073735086597860865612828140976653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3829789186244679688161099689749837765629174073735086597860865612828140976653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19148945931223398440805498448749188828145870368675432989304328064140704883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3829789186244679688161099689749837765629174073735086597860865612828140976653 + (11974609553614732494310450152728544869400121593648458124102446443438944375 : Int) * 5) * (19148945931223398440805498448749188828145870368675432989304328064140704883265 : Int) = (3889662234012753350632651940513480489976174681703328888481377845045335698528 : Int) * 5 * 3829789186244679688161099689749837765629174073735086597860865612828140976653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH3)) = N3.frac (3889662234012753350632651940513480489976174681703328888481377845045335698528) (19148945931223398440805498448749188828145870368675432989304328064140704883265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19148945931223398440805498448749188828145870368675432989304328064140704883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19148945931223398440805498448749188828145870368675432989304328064140704883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3889662234012753350632651940513480489976174681703328888481377845045335698528 : Int) * 19148945931223398440805498448749188828145870368675432989304328064140704883265 = (3889662234012753350632651940513480489976174681703328888481377845045335698528 : Int) * 19148945931223398440805498448749188828145870368675432989304328064140704883265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH3)) = q11EdgeS001G024082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 2 3 q11EdgeS001G024082F04LogH3 q11EdgeS001G024082F04LogH2 q11EdgeS001G024082F04LogH3_exact hBridge32
theorem q11EdgeS001G024082F04LogH1_exact : hsum (q11EdgeS001G024082F04LogY ^ 2) 1 5 = q11EdgeS001G024082F04LogH1 := by
  have hBridge1 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt2 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge6 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge8 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogH1 = N3.frac (14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037) (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F04LogH2 = N3.frac (3889662234012753350632651940513480489976174681703328888481377845045335698528) (19148945931223398440805498448749188828145870368675432989304328064140704883265) := rfl
  have hInt19 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19148945931223398440805498448749188828145870368675432989304328064140704883265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14084331864905087811645459960646843831366935414807485792191650894470686618001283959924752738558537037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79142718678512806850625 : Int) * (3889662234012753350632651940513480489976174681703328888481377845045335698528 : Int) * (14084331864905087811645459960646843831366935414807485792191650894470686618001283959924752738558537037 : Int) = (61567688788181397386708189530194404775546500906410963219400253466025119311270094113178405625676000 : Int) * 3677573667890465507569729 * 19148945931223398440805498448749188828145870368675432989304328064140704883265 := rfl
  have hBridge23 : ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH2) = N3.frac (61567688788181397386708189530194404775546500906410963219400253466025119311270094113178405625676000) (14084331864905087811645459960646843831366935414807485792191650894470686618001283959924752738558537037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14084331864905087811645459960646843831366935414807485792191650894470686618001283959924752738558537037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14084331864905087811645459960646843831366935414807485792191650894470686618001283959924752738558537037 + (61567688788181397386708189530194404775546500906410963219400253466025119311270094113178405625676000 : Int) * 3) * (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 : Int) = (14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037 : Int) * 3 * 14084331864905087811645459960646843831366935414807485792191650894470686618001283959924752738558537037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH2)) = N3.frac (14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037) (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037 : Int) * 42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 = (14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037 : Int) * 42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH2)) = q11EdgeS001G024082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 1 4 q11EdgeS001G024082F04LogH2 q11EdgeS001G024082F04LogH1 q11EdgeS001G024082F04LogH2_exact hBridge32
theorem q11EdgeS001G024082F04LogH0_exact : hsum (q11EdgeS001G024082F04LogY ^ 2) 0 6 = q11EdgeS001G024082F04LogH0 := by
  have hBridge1 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt2 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge6 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge8 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082F04LogH0 = N3.frac (52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348) (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082F04LogH1 = N3.frac (14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037) (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111) := rfl
  have hInt19 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79142718678512806850625 : Int) * (14269034931269632003805584529237427045693574917526718681849851654868761975935094242264287955435565037 : Int) * (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) = (376430072459781603302111098374453668121033573095371489436114721626280317282610421293170715700269614984866231180913777199375 : Int) * 3677573667890465507569729 * 42252995594715263434936379881940531494100806244422457376574952683412059854003851879774258215675611111 := rfl
  have hBridge23 : ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH1) = N3.frac (376430072459781603302111098374453668121033573095371489436114721626280317282610421293170715700269614984866231180913777199375) (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 + (376430072459781603302111098374453668121033573095371489436114721626280317282610421293170715700269614984866231180913777199375 : Int) * 1) * (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) = (52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348 : Int) * 1 * 51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH1)) = N3.frac (52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348) (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348 : Int) * 51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 = (52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348 : Int) * 51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082F04LogY ^ 2) * q11EdgeS001G024082F04LogH1)) = q11EdgeS001G024082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 0 5 q11EdgeS001G024082F04LogH1 q11EdgeS001G024082F04LogH0 q11EdgeS001G024082F04LogH1_exact hBridge32
theorem q11EdgeS001G024082F04LogP0_exact : (q11EdgeS001G024082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F04LogP0 := by
  have hBridge1 : q11EdgeS001G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082F04LogP1_exact : (q11EdgeS001G024082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F04LogP1 := by
  have hBridge1 : q11EdgeS001G024082F04LogP1 = N3.frac (79142718678512806850625) (3677573667890465507569729) := rfl
  have hBridge2 : q11EdgeS001G024082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt4 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge8 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge10 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79142718678512806850625 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1 * 3677573667890465507569729 := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogP0 * (q11EdgeS001G024082F04LogY ^ 2)) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79142718678512806850625 : Int) * 3677573667890465507569729 = (79142718678512806850625 : Int) * 3677573667890465507569729 := rfl
  have hBridge19 : (q11EdgeS001G024082F04LogP0 * (q11EdgeS001G024082F04LogY ^ 2)) = q11EdgeS001G024082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 0 q11EdgeS001G024082F04LogP0 q11EdgeS001G024082F04LogP1 q11EdgeS001G024082F04LogP0_exact hBridge19
theorem q11EdgeS001G024082F04LogP2_exact : (q11EdgeS001G024082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F04LogP2 := by
  have hBridge1 : q11EdgeS001G024082F04LogP2 = N3.frac (6263569919826219924314594057813547931062890625) (13524548082761331893813377893623901094999797133441) := rfl
  have hBridge2 : q11EdgeS001G024082F04LogP1 = N3.frac (79142718678512806850625) (3677573667890465507569729) := rfl
  have hBridge3 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt4 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge8 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge10 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge9.trans hBridge8
  have hInt11 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13524548082761331893813377893623901094999797133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79142718678512806850625 : Int) * (79142718678512806850625 : Int) * (13524548082761331893813377893623901094999797133441 : Int) = (6263569919826219924314594057813547931062890625 : Int) * 3677573667890465507569729 * 3677573667890465507569729 := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogP1 * (q11EdgeS001G024082F04LogY ^ 2)) = N3.frac (6263569919826219924314594057813547931062890625) (13524548082761331893813377893623901094999797133441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13524548082761331893813377893623901094999797133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13524548082761331893813377893623901094999797133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6263569919826219924314594057813547931062890625 : Int) * 13524548082761331893813377893623901094999797133441 = (6263569919826219924314594057813547931062890625 : Int) * 13524548082761331893813377893623901094999797133441 := rfl
  have hBridge19 : (q11EdgeS001G024082F04LogP1 * (q11EdgeS001G024082F04LogY ^ 2)) = q11EdgeS001G024082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 1 q11EdgeS001G024082F04LogP1 q11EdgeS001G024082F04LogP2 q11EdgeS001G024082F04LogP1_exact hBridge19
theorem q11EdgeS001G024082F04LogP3_exact : (q11EdgeS001G024082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F04LogP3 := by
  have hBridge1 : q11EdgeS001G024082F04LogP3 = N3.frac (495715952088001539682443937073994484525691994947844439300215087890625) (49737521899281554391702593373374516436742520438118007764426826140625207489) := rfl
  have hBridge2 : q11EdgeS001G024082F04LogP2 = N3.frac (6263569919826219924314594057813547931062890625) (13524548082761331893813377893623901094999797133441) := rfl
  have hBridge3 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt4 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge8 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge10 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge9.trans hBridge8
  have hInt11 : (13524548082761331893813377893623901094999797133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49737521899281554391702593373374516436742520438118007764426826140625207489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6263569919826219924314594057813547931062890625 : Int) * (79142718678512806850625 : Int) * (49737521899281554391702593373374516436742520438118007764426826140625207489 : Int) = (495715952088001539682443937073994484525691994947844439300215087890625 : Int) * 13524548082761331893813377893623901094999797133441 * 3677573667890465507569729 := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogP2 * (q11EdgeS001G024082F04LogY ^ 2)) = N3.frac (495715952088001539682443937073994484525691994947844439300215087890625) (49737521899281554391702593373374516436742520438118007764426826140625207489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49737521899281554391702593373374516436742520438118007764426826140625207489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49737521899281554391702593373374516436742520438118007764426826140625207489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (495715952088001539682443937073994484525691994947844439300215087890625 : Int) * 49737521899281554391702593373374516436742520438118007764426826140625207489 = (495715952088001539682443937073994484525691994947844439300215087890625 : Int) * 49737521899281554391702593373374516436742520438118007764426826140625207489 := rfl
  have hBridge19 : (q11EdgeS001G024082F04LogP2 * (q11EdgeS001G024082F04LogY ^ 2)) = q11EdgeS001G024082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 2 q11EdgeS001G024082F04LogP2 q11EdgeS001G024082F04LogP3 q11EdgeS001G024082F04LogP2_exact hBridge19
theorem q11EdgeS001G024082F04LogP4_exact : (q11EdgeS001G024082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F04LogP4 := by
  have hBridge1 : q11EdgeS001G024082F04LogP4 = N3.frac (39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625) (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481) := rfl
  have hBridge2 : q11EdgeS001G024082F04LogP3 = N3.frac (495715952088001539682443937073994484525691994947844439300215087890625) (49737521899281554391702593373374516436742520438118007764426826140625207489) := rfl
  have hBridge3 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt4 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge8 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge10 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge9.trans hBridge8
  have hInt11 : (49737521899281554391702593373374516436742520438118007764426826140625207489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (495715952088001539682443937073994484525691994947844439300215087890625 : Int) * (79142718678512806850625 : Int) * (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 : Int) = (39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625 : Int) * 49737521899281554391702593373374516436742520438118007764426826140625207489 * 3677573667890465507569729 := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogP3 * (q11EdgeS001G024082F04LogY ^ 2)) = N3.frac (39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625) (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625 : Int) * 182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 = (39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625 : Int) * 182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 := rfl
  have hBridge19 : (q11EdgeS001G024082F04LogP3 * (q11EdgeS001G024082F04LogY ^ 2)) = q11EdgeS001G024082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 3 q11EdgeS001G024082F04LogP3 q11EdgeS001G024082F04LogP4 q11EdgeS001G024082F04LogP3_exact hBridge19
theorem q11EdgeS001G024082F04LogP5_exact : (q11EdgeS001G024082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F04LogP5 := by
  have hBridge1 : q11EdgeS001G024082F04LogP5 = N3.frac (3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625) (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649) := rfl
  have hBridge2 : q11EdgeS001G024082F04LogP4 = N3.frac (39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625) (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481) := rfl
  have hBridge3 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt4 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge8 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge10 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge9.trans hBridge8
  have hInt11 : (182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39232308140551839090513335429768584996514506608632090150871547403868741086700048980712890625 : Int) * (79142718678512806850625 : Int) * (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 : Int) = (3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625 : Int) * 182913400842923218333057921566842127680090070322175140158333128499619306727289402076944840760500481 * 3677573667890465507569729 := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogP4 * (q11EdgeS001G024082F04LogY ^ 2)) = N3.frac (3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625) (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625 : Int) * 672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 = (3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625 : Int) * 672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 := rfl
  have hBridge19 : (q11EdgeS001G024082F04LogP4 * (q11EdgeS001G024082F04LogY ^ 2)) = q11EdgeS001G024082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 4 q11EdgeS001G024082F04LogP4 q11EdgeS001G024082F04LogP5 q11EdgeS001G024082F04LogP4_exact hBridge19
theorem q11EdgeS001G024082F04LogP6_exact : (q11EdgeS001G024082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F04LogP6 := by
  have hBridge1 : q11EdgeS001G024082F04LogP6 = N3.frac (245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625) (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121) := rfl
  have hBridge2 : q11EdgeS001G024082F04LogP5 = N3.frac (3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625) (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649) := rfl
  have hBridge3 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hInt4 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge8 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge10 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge9.trans hBridge8
  have hInt11 : (672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3104951526276422081196326222979183256877583066017566587949659824288504543985820307906935142814391212558746337890625 : Int) * (79142718678512806850625 : Int) * (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 : Int) = (245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625 : Int) * 672677506444228105367444367863825908348610109014975038444471499182395871916652085605211330350930227061162860569048045539649 * 3677573667890465507569729 := rfl
  have hBridge15 : (q11EdgeS001G024082F04LogP5 * (q11EdgeS001G024082F04LogY ^ 2)) = N3.frac (245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625) (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625 : Int) * 2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 = (245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625 : Int) * 2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 := rfl
  have hBridge19 : (q11EdgeS001G024082F04LogP5 * (q11EdgeS001G024082F04LogY ^ 2)) = q11EdgeS001G024082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04LogY ^ 2) 5 q11EdgeS001G024082F04LogP5 q11EdgeS001G024082F04LogP6 q11EdgeS001G024082F04LogP5_exact hBridge19
def q11EdgeS001G024082F04LogPositive : QI := ⟨((4247803098527 : Rat) / 1099511627776), ((4247803098595 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082F04LogPositive_exact : logPos q11EdgeS001G024082F04LogArgument q11EdgeS001G024082F04LogK = q11EdgeS001G024082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082F04LogArgument q11EdgeS001G024082F04LogK q11EdgeS001G024082F04LogDown q11EdgeS001G024082F04LogUp q11EdgeS001G024082F04LogY q11EdgeS001G024082F04LogH0 q11EdgeS001G024082F04LogP6 q11EdgeS001G024082F04LogPositive
    q11EdgeS001G024082F04LogDown_exact q11EdgeS001G024082F04LogUp_exact q11EdgeS001G024082F04LogY_exact q11EdgeS001G024082F04LogH0_exact q11EdgeS001G024082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F04LogDown = N3.frac (818188470751) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082F04LogUp = N3.frac (25568389711) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G024082F04LogY = N3.frac (-281323157025) (1917700098527) := rfl
  have hBridge7 : q11EdgeS001G024082F04LogH0 = N3.frac (52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348) (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973) := rfl
  have hBridge8 : q11EdgeS001G024082F04LogP6 = N3.frac (245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625) (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818188470751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818188470750 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917700098527 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917700098526 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281323157025 : Int) * 1 < (0 : Int) * 1917700098527 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281323157024 rfl
  have hBridge16 : q11EdgeS001G024082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082F04LogY) = N3.frac (281323157025) (1917700098527) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281323157025) (1917700098527))
  have hInt18 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281323157025 : Int) * (52172598068665345716595327423889048610964011967248449449660420158670762454864821012894443152721897098694406494997613283752348 : Int) * (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 : Int) = (-14677359998873352785205658445252027558560086875286214701714593213225210321366410516959022980803118313651898440881393438825287677616444700 : Int) * 1917700098527 * 51796167996205564113293216325514594942842978394153077960224305437044482137582210591601272437021627483709540263816699506552973 := rfl
  have hBridge22 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0) = N3.frac (-14677359998873352785205658445252027558560086875286214701714593213225210321366410516959022980803118313651898440881393438825287677616444700) (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-14677359998873352785205658445252027558560086875286214701714593213225210321366410516959022980803118313651898440881393438825287677616444700 : Int) * (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 : Int) = (-29354719997746705570411316890504055117120173750572429403429186426450420642732821033918045961606236627303796881762786877650575355232889400 : Int) * 1 * 99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) = N3.frac (-29354719997746705570411316890504055117120173750572429403429186426450420642732821033918045961606236627303796881762786877650575355232889400) (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4744046937831905959514214972748779683101883841902145600681410754021949358319351511720111248669388849162230947463523329506616930312316839101773977852013829916767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281323157025 : Int) * (245734305154513838050041218893007295631996421749299098019478572082356718764527932346330277309706040101554944524679391965925693511962890625 : Int) * (4744046937831905959514214972748779683101883841902145600681410754021949358319351511720111248669388849162230947463523329506616930312316839101773977852013829916767 : Int) = (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625 : Int) * 1917700098527 * 2473821084681512201647213996482101606982248949659541814452591334124984607074617057141010825330873057197320353018272361513946898590848809324301685121 := rfl
  have hBridge32 : ((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) = N3.frac (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625) (4744046937831905959514214972748779683101883841902145600681410754021949358319351511720111248669388849162230947463523329506616930312316839101773977852013829916767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917700098527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281323157025 : Int) * (-281323157025 : Int) * (3677573667890465507569729 : Int) = (79142718678512806850625 : Int) * 1917700098527 * 1917700098527 := rfl
  have hBridge37 : (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) = N3.frac (79142718678512806850625) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082F04LogY ^ 2) = (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogY) := pow_two q11EdgeS001G024082F04LogY
  have hBridge39 : (q11EdgeS001G024082F04LogY ^ 2) = N3.frac (79142718678512806850625) (3677573667890465507569729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3677573667890465507569729 - (79142718678512806850625 : Int) * 1) * (3677573667890465507569729 : Int) = (3598430949211952700719104 : Int) * 1 * 3677573667890465507569729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2)) = N3.frac (3598430949211952700719104) (3677573667890465507569729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4744046937831905959514214972748779683101883841902145600681410754021949358319351511720111248669388849162230947463523329506616930312316839101773977852013829916767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3677573667890465507569729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4641953327722428353764861553776681880616318284191551547522911792358927460344354877746143238740819127188212442021436185872168619231280261625435936473524199227392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3598430949211952700719104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625 : Int) * 3677573667890465507569729 * (4641953327722428353764861553776681880616318284191551547522911792358927460344354877746143238740819127188212442021436185872168619231280261625435936473524199227392 : Int) = (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625 : Int) * 4744046937831905959514214972748779683101883841902145600681410754021949358319351511720111248669388849162230947463523329506616930312316839101773977852013829916767 * (3598430949211952700719104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))) = N3.frac (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625) (4641953327722428353764861553776681880616318284191551547522911792358927460344354877746143238740819127188212442021436185872168619231280261625435936473524199227392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4641953327722428353764861553776681880616318284191551547522911792358927460344354877746143238740819127188212442021436185872168619231280261625435936473524199227392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625 : Int) * (2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 : Int) = (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625 : Int) * 1 * 4641953327722428353764861553776681880616318284191551547522911792358927460344354877746143238740819127188212442021436185872168619231280261625435936473524199227392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2)))) = N3.frac (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625) (2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G024082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G024082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G024082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25568389711 : Int) * 1099511627776 - (818188470751 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G024082F04LogUp - q11EdgeS001G024082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818188470751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818188470751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818188470751 : Int) = (1 : Int) * 1099511627776 * (818188470751 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082F04LogUp - q11EdgeS001G024082F04LogDown) / q11EdgeS001G024082F04LogDown) = N3.frac (1) (818188470751) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-29354719997746705570411316890504055117120173750572429403429186426450420642732821033918045961606236627303796881762786877650575355232889400 : Int) * 2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 - (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625 : Int) * 99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771) * (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) = (-52815466477994451674553910422719912669262737104257756666322111815447370762121824219678410974620729989114738388316078337604368810699723332859367908326158554626925 : Int) * 99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 * 2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) = N3.frac (-52815466477994451674553910422719912669262737104257756666322111815447370762121824219678410974620729989114738388316078337604368810699723332859367908326158554626925) (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52815466477994451674553910422719912669262737104257756666322111815447370762121824219678410974620729989114738388316078337604368810699723332859367908326158554626925 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592) * (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 : Int) = (329227527859586869202443504680041018053132785978376881533589416196051769102834481791792177644794665694805264763231349305220704872441463726466143773209503060764459726608556411567 : Int) * 178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) + ((q11EdgeS001G024082F04LogK : Rat) * L2.lo)) = N3.frac (329227527859586869202443504680041018053132785978376881533589416196051769102834481791792177644794665694805264763231349305220704872441463726466143773209503060764459726608556411567) (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-29354719997746705570411316890504055117120173750572429403429186426450420642732821033918045961606236627303796881762786877650575355232889400 : Int) * 2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 + (69130750515412563349287165630359888103550725970016195335824636842547620425057055511465249286110226876080688605181544573811637325347959995269775390625 : Int) * 99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771) * (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) = (-52815466467348316095180375666929689162187314336310944866939617733730376688369490674219624425855081599053763449399652292406410946332731184755782069054613144470675 : Int) * 99329516469644454462208016337880063625866475599957489845042462723640345190923096821076223111174944427939676451371158216784588604244770771 * 2320976663861214176882430776888340940308159142095775773761455896179463730172177438873071619370409563594106221010718092936084309615640130812717968236762099613696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) = N3.frac (-52815466467348316095180375666929689162187314336310944866939617733730376688369490674219624425855081599053763449399652292406410946332731184755782069054613144470675) (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818188470751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52815466467348316095180375666929689162187314336310944866939617733730376688369490674219624425855081599053763449399652292406410946332731184755782069054613144470675 : Int) * 818188470751 + (1 : Int) * 178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592) * (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) = (-52815466467129888178500892116894261476749757313978275072448942842018525431983271477465107650483528860859487221071911702828447191376580663753774733507496751400083 : Int) * 178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 * 818188470751 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) + ((q11EdgeS001G024082F04LogUp - q11EdgeS001G024082F04LogDown) / q11EdgeS001G024082F04LogDown)) = N3.frac (-52815466467129888178500892116894261476749757313978275072448942842018525431983271477465107650483528860859487221071911702828447191376580663753774733507496751400083) (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52815466467129888178500892116894261476749757313978275072448942842018525431983271477465107650483528860859487221071911702828447191376580663753774733507496751400083 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592) * (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 : Int) = (329227527864767496785530142903941589944074721903480019078362297940950133044797842276033766031080803802588873321596835380219750575103976709808345066134902623439133618308053677393 : Int) * 178715203117313491619947169820402252403728253941374734579632104005818707223257662793226514691521536396746179017825293156078491840404290072579283554230681670254592 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) + ((q11EdgeS001G024082F04LogUp - q11EdgeS001G024082F04LogDown) / q11EdgeS001G024082F04LogDown)) + ((q11EdgeS001G024082F04LogK : Rat) * L2.hi)) = N3.frac (329227527864767496785530142903941589944074721903480019078362297940950133044797842276033766031080803802588873321596835380219750575103976709808345066134902623439133618308053677393) (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247803098527 : Int) * 85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 ≤ (329227527859586869202443504680041018053132785978376881533589416196051769102834481791792177644794665694805264763231349305220704872441463726466143773209503060764459726608556411567 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61334767782279733638598451986634687301516873619285656340053033726150936104903414095834185700915183480594687079942794516574101033559687846368953459893466340569800051553564884992 rfl
  have hInt115 : (329227527859586869202443504680041018053132785978376881533589416196051769102834481791792177644794665694805264763231349305220704872441463726466143773209503060764459726608556411567 : Int) * 1099511627776 < ((4247803098527 : Int)+1) * 85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23883281799874297933718275565971062021244783113929072291744806395031842836850766236934499969709328427338633450865317225482980112873327057929487260774697755430199948446435115007 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) + ((q11EdgeS001G024082F04LogK : Rat) * L2.lo))) = N3.frac (4247803098527) 1099511627776 := root129_rdn_cert (4247803098527 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247803098595 : Int)-1) * 85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 < (329227527864767496785530142903941589944074721903480019078362297940950133044797842276033766031080803802588873321596835380219750575103976709808345066134902623439133618308053677393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47885712558793898289917053748927801587329055031950125565153067114303226386917775241581031962972867228702507775461265979827011711865405677831291266755694901052773840760202067967 rfl
  have hInt119 : (329227527864767496785530142903941589944074721903480019078362297940950133044797842276033766031080803802588873321596835380219750575103976709808345066134902623439133618308053677393 : Int) * 1099511627776 ≤ (4247803098595 : Int) * 85218049582154031572316727552605749322761656733214728631797840121182778941754180332768685670624511907933320530808111742057081146433014904298440720668164096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37332337023360133282399673803677947735432601701264603066644773006879552554836405091187653707651644679230812755346845762230069434567609226467149453912469194947226159239797932032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) + ((q11EdgeS001G024082F04LogUp - q11EdgeS001G024082F04LogDown) / q11EdgeS001G024082F04LogDown)) + ((q11EdgeS001G024082F04LogK : Rat) * L2.hi))) = N3.frac (4247803098595) 1099511627776 := root129_rup_cert (4247803098595 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082F04LogPositive.lo = N3.frac (4247803098527) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G024082F04LogPositive.hi = N3.frac (4247803098595) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247803098527 : Int) * 1099511627776 = (4247803098527 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) + ((q11EdgeS001G024082F04LogK : Rat) * L2.lo))) = q11EdgeS001G024082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247803098595 : Int) * 1099511627776 = (4247803098595 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082F04LogY * q11EdgeS001G024082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082F04LogY) * q11EdgeS001G024082F04LogP6) / ((1 : Rat) - (q11EdgeS001G024082F04LogY ^ 2))))) + ((q11EdgeS001G024082F04LogUp - q11EdgeS001G024082F04LogDown) / q11EdgeS001G024082F04LogDown)) + ((q11EdgeS001G024082F04LogK : Rat) * L2.hi))) = q11EdgeS001G024082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082F04LogValue : QI := ⟨((4247803098527 : Rat) / 1099511627776), ((4247803098595 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G024082F04LogValue_exact : logI q11EdgeS001G024082F04LogArgument = q11EdgeS001G024082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082F04LogArgument q11EdgeS001G024082F04LogK q11EdgeS001G024082F04LogPositive q11EdgeS001G024082F04LogValue q11EdgeS001G024082F04LogK_exact q11EdgeS001G024082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F04LogArgument = N3.frac (74779086141321196996424485953816183354198041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (74779086141321196996424485953816183354198041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74779086141321196996424485953816183354198040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F04LogPositive.lo = N3.frac (4247803098527) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082F04LogPositive.hi = N3.frac (4247803098595) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G024082F04LogValue.lo = N3.frac (4247803098527) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082F04LogValue.hi = N3.frac (4247803098595) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4247803098527 : Int) * 1099511627776 = (4247803098527 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082F04LogPositive.lo = q11EdgeS001G024082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247803098595 : Int) * 1099511627776 = (4247803098595 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G024082F04LogPositive.hi = q11EdgeS001G024082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082F04AtanMagnitude : Rat := ((8646328693313326183429 : Rat) / 141726033275000000000)
def q11EdgeS001G024082F04AtanReduced : Rat := ((141726033275000000000 : Rat) / 8646328693313326183429)
def q11EdgeS001G024082F04AtanRatio : Rat := ((141726033275000000000 : Rat) / 8646328693313326183429)
def q11EdgeS001G024082F04AtanDown : Rat := ((9011305669 : Rat) / 549755813888)
def q11EdgeS001G024082F04AtanUp : Rat := ((18022611339 : Rat) / 1099511627776)
def q11EdgeS001G024082F04AtanIndex : Nat := 0
theorem q11EdgeS001G024082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082F04AtanArgument = q11EdgeS001G024082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082F04AtanArgument = N3.frac (8646328693313326183429) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (8646328693313326183429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8646328693313326183429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082F04AtanMagnitude = N3.frac (8646328693313326183429) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8646328693313326183429 : Int) * 141726033275000000000 = (8646328693313326183429 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082F04AtanArgument = q11EdgeS001G024082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082F04AtanMagnitude = q11EdgeS001G024082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G024082F04AtanMagnitude = N3.frac (8646328693313326183429) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (8646328693313326183429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8504602660038326183428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (8646328693313326183429 : Int) = (141726033275000000000 : Int) * 1 * (8646328693313326183429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082F04AtanMagnitude) = N3.frac (141726033275000000000) (8646328693313326183429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082F04AtanReduced = N3.frac (141726033275000000000) (8646328693313326183429) := rfl
  have hInt14 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 8646328693313326183429 = (141726033275000000000 : Int) * 8646328693313326183429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082F04AtanMagnitude) = q11EdgeS001G024082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082F04AtanIndex_exact : atIdx q11EdgeS001G024082F04AtanReduced = q11EdgeS001G024082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G024082F04AtanReduced = N3.frac (141726033275000000000) (8646328693313326183429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8646328693313326183429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8646328693313326183428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 8646328693313326183429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7512520427113326183428 rfl
  have hBridge13 : q11EdgeS001G024082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082F04AtanIndex]
theorem q11EdgeS001G024082F04AtanRatio_exact : (q11EdgeS001G024082F04AtanReduced - (q11EdgeS001G024082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082F04AtanReduced * ((q11EdgeS001G024082F04AtanIndex : Rat) / 4)) = q11EdgeS001G024082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G024082F04AtanReduced = N3.frac (141726033275000000000) (8646328693313326183429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 8646328693313326183429) * (8646328693313326183429 : Int) = (141726033275000000000 : Int) * 8646328693313326183429 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082F04AtanReduced - ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (8646328693313326183429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8646328693313326183429 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082F04AtanReduced * ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082F04AtanReduced * ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (8646328693313326183429 : Int) = (141726033275000000000 : Int) * 8646328693313326183429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F04AtanReduced - ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F04AtanReduced * ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (8646328693313326183429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082F04AtanRatio = N3.frac (141726033275000000000) (8646328693313326183429) := rfl
  have hInt35 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8646328693313326183429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 8646328693313326183429 = (141726033275000000000 : Int) * 8646328693313326183429 := rfl
  have hBridge38 : ((q11EdgeS001G024082F04AtanReduced - ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082F04AtanReduced * ((q11EdgeS001G024082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082F04AtanDown_exact : rdn q11EdgeS001G024082F04AtanRatio = q11EdgeS001G024082F04AtanDown := by
  have hBridge1 : q11EdgeS001G024082F04AtanRatio = N3.frac (141726033275000000000) (8646328693313326183429) := rfl
  have hInt2 : 0 < (8646328693313326183429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18022611338 : Int) * 8646328693313326183429 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4247312986440236881998 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((18022611338 : Int)+1) * 8646328693313326183429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4399015706873089301430 rfl
  have hBridge5 : (rdn q11EdgeS001G024082F04AtanRatio) = N3.frac (18022611338) 1099511627776 := root129_rdn_cert (18022611338 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18022611338 : Int) * 549755813888 = (9011305669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082F04AtanRatio) = q11EdgeS001G024082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082F04AtanUp_exact : rup q11EdgeS001G024082F04AtanRatio = q11EdgeS001G024082F04AtanUp := by
  have hBridge1 : q11EdgeS001G024082F04AtanRatio = N3.frac (141726033275000000000) (8646328693313326183429) := rfl
  have hInt2 : 0 < (8646328693313326183429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18022611339 : Int)-1) * 8646328693313326183429 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4247312986440236881997 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (18022611339 : Int) * 8646328693313326183429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4399015706873089301431 rfl
  have hBridge5 : (rup q11EdgeS001G024082F04AtanRatio) = N3.frac (18022611339) 1099511627776 := root129_rup_cert (18022611339 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082F04AtanUp = N3.frac (18022611339) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18022611339 : Int) * 1099511627776 = (18022611339 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082F04AtanRatio) = q11EdgeS001G024082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082F04AtanH0 : Rat := ((8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G024082F04AtanH1 : Rat := ((9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G024082F04AtanH2 : Rat := ((19127970001484620640177800310373766894902363587988609431932132265095300717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G024082F04AtanH3 : Rat := ((9041152039986721403192926299510442903718442291919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G024082F04AtanH4 : Rat := ((3323815171271488866603935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G024082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082F04AtanP1 : Rat := ((81203629860151537561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G024082F04AtanP2 : Rat := ((6594029502464494419626685306552393828721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G024082F04AtanP3 : Rat := ((535459131005046005791366385985429559586277808288575832089481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G024082F04AtanP4 : Rat := ((43481225079372147817281216541617128846736534456394560643672201889261045484495841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G024082F04AtanP5 : Rat := ((3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G024082F04AtanP6 : Rat := ((286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G024082F04AtanH6_exact : hsum (-q11EdgeS001G024082F04AtanDown ^ 2) 6 0 = q11EdgeS001G024082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge8 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (-81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082F04AtanH5_exact : hsum (-q11EdgeS001G024082F04AtanDown ^ 2) 5 1 = q11EdgeS001G024082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge8 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (-81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-81203629860151537561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH6)) = q11EdgeS001G024082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F04AtanDown ^ 2) 5 0 q11EdgeS001G024082F04AtanH6 q11EdgeS001G024082F04AtanH5 q11EdgeS001G024082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a4a50e5f2e69fa93 : q11EdgeS001G024082F04AtanH4 = N3.frac (3323815171271488866603935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanH4_exact : hsum (-q11EdgeS001G024082F04AtanDown ^ 2) 4 2 = q11EdgeS001G024082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge8 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (-81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F04AtanH4 = N3.frac (3323815171271488866603935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4a50e5f2e69fa93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-81203629860151537561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-81203629860151537561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH5) = N3.frac (-81203629860151537561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-81203629860151537561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323815171271488866603935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH5)) = N3.frac (3323815171271488866603935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323815171271488866603935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323815171271488866603935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH5)) = q11EdgeS001G024082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F04AtanDown ^ 2) 4 1 q11EdgeS001G024082F04AtanH5 q11EdgeS001G024082F04AtanH4 q11EdgeS001G024082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7e60836211281da6 : q11EdgeS001G024082F04AtanH3 = N3.frac (9041152039986721403192926299510442903718442291919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanH3_exact : hsum (-q11EdgeS001G024082F04AtanDown ^ 2) 3 3 = q11EdgeS001G024082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge8 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (-81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F04AtanH3 = N3.frac (9041152039986721403192926299510442903718442291919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e60836211281da6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F04AtanH4 = N3.frac (3323815171271488866603935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a4a50e5f2e69fa93
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-81203629860151537561 : Int) * (3323815171271488866603935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-269905856891486170339086131651182914662902535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH4) = N3.frac (-269905856891486170339086131651182914662902535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-269905856891486170339086131651182914662902535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041152039986721403192926299510442903718442291919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH4)) = N3.frac (9041152039986721403192926299510442903718442291919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041152039986721403192926299510442903718442291919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041152039986721403192926299510442903718442291919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH4)) = q11EdgeS001G024082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F04AtanDown ^ 2) 3 2 q11EdgeS001G024082F04AtanH4 q11EdgeS001G024082F04AtanH3 q11EdgeS001G024082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_740633f39cb61f79 : q11EdgeS001G024082F04AtanH2 = N3.frac (19127970001484620640177800310373766894902363587988609431932132265095300717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanH2_exact : hsum (-q11EdgeS001G024082F04AtanDown ^ 2) 2 4 = q11EdgeS001G024082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge8 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (-81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F04AtanH2 = N3.frac (19127970001484620640177800310373766894902363587988609431932132265095300717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_740633f39cb61f79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F04AtanH3 = N3.frac (9041152039986721403192926299510442903718442291919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7e60836211281da6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-81203629860151537561 : Int) * (9041152039986721403192926299510442903718442291919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-734174363764435718268587971629531858422096573540419795676976655269559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH3) = N3.frac (-734174363764435718268587971629531858422096573540419795676976655269559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-734174363764435718268587971629531858422096573540419795676976655269559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127970001484620640177800310373766894902363587988609431932132265095300717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH3)) = N3.frac (19127970001484620640177800310373766894902363587988609431932132265095300717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127970001484620640177800310373766894902363587988609431932132265095300717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127970001484620640177800310373766894902363587988609431932132265095300717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH3)) = q11EdgeS001G024082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F04AtanDown ^ 2) 2 3 q11EdgeS001G024082F04AtanH3 q11EdgeS001G024082F04AtanH2 q11EdgeS001G024082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d180d33544655bb : q11EdgeS001G024082F04AtanH1 = N3.frac (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanH1_exact : hsum (-q11EdgeS001G024082F04AtanDown ^ 2) 1 5 = q11EdgeS001G024082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge8 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (-81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F04AtanH1 = N3.frac (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d180d33544655bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F04AtanH2 = N3.frac (19127970001484620640177800310373766894902363587988609431932132265095300717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_740633f39cb61f79
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-81203629860151537561 : Int) * (19127970001484620640177800310373766894902363587988609431932132265095300717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1553260595976639390868420486783407287652952137271804629717980735864458787889642556923215731237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH2) = N3.frac (-1553260595976639390868420486783407287652952137271804629717980735864458787889642556923215731237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1553260595976639390868420486783407287652952137271804629717980735864458787889642556923215731237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH2)) = N3.frac (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH2)) = q11EdgeS001G024082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F04AtanDown ^ 2) 1 4 q11EdgeS001G024082F04AtanH2 q11EdgeS001G024082F04AtanH1 q11EdgeS001G024082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c817cadf5e252a3b : q11EdgeS001G024082F04AtanH0 = N3.frac (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanH0_exact : hsum (-q11EdgeS001G024082F04AtanDown ^ 2) 0 6 = q11EdgeS001G024082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge8 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (-81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082F04AtanH0 = N3.frac (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c817cadf5e252a3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082F04AtanH1 = N3.frac (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d180d33544655bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-81203629860151537561 : Int) * (9635419499125316896414795917895375547267517842089032684779786148305790944636484713991987762439643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-782431038554258954981780340900049813963717074713555699168613965154879324577816700808479436191970509161601930909930723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH1) = N3.frac (-782431038554258954981780340900049813963717074713555699168613965154879324577816700808479436191970509161601930909930723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-782431038554258954981780340900049813963717074713555699168613965154879324577816700808479436191970509161601930909930723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH1)) = N3.frac (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082F04AtanDown ^ 2)) * q11EdgeS001G024082F04AtanH1)) = q11EdgeS001G024082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082F04AtanDown ^ 2) 0 5 q11EdgeS001G024082F04AtanH1 q11EdgeS001G024082F04AtanH0 q11EdgeS001G024082F04AtanH1_exact hBridge33
theorem q11EdgeS001G024082F04AtanP0_exact : (q11EdgeS001G024082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5e633f8dc0ac54e9 : q11EdgeS001G024082F04AtanP1 = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanP1_exact : (q11EdgeS001G024082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G024082F04AtanP1 = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e633f8dc0ac54e9
  have hBridge2 : q11EdgeS001G024082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge10 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (81203629860151537561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04AtanP0 * (q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81203629860151537561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (81203629860151537561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F04AtanP0 * (q11EdgeS001G024082F04AtanDown ^ 2)) = q11EdgeS001G024082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04AtanDown ^ 2) 0 q11EdgeS001G024082F04AtanP0 q11EdgeS001G024082F04AtanP1 q11EdgeS001G024082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_99c124b296646d8a : q11EdgeS001G024082F04AtanP2 = N3.frac (6594029502464494419626685306552393828721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanP2_exact : (q11EdgeS001G024082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G024082F04AtanP2 = N3.frac (6594029502464494419626685306552393828721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99c124b296646d8a
  have hBridge2 : q11EdgeS001G024082F04AtanP1 = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5e633f8dc0ac54e9
  have hBridge3 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge10 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81203629860151537561 : Int) * (81203629860151537561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6594029502464494419626685306552393828721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04AtanP1 * (q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (6594029502464494419626685306552393828721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6594029502464494419626685306552393828721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6594029502464494419626685306552393828721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F04AtanP1 * (q11EdgeS001G024082F04AtanDown ^ 2)) = q11EdgeS001G024082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04AtanDown ^ 2) 1 q11EdgeS001G024082F04AtanP1 q11EdgeS001G024082F04AtanP2 q11EdgeS001G024082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ce1ce25cdf7bd831 : q11EdgeS001G024082F04AtanP3 = N3.frac (535459131005046005791366385985429559586277808288575832089481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanP3_exact : (q11EdgeS001G024082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G024082F04AtanP3 = N3.frac (535459131005046005791366385985429559586277808288575832089481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ce1ce25cdf7bd831
  have hBridge2 : q11EdgeS001G024082F04AtanP2 = N3.frac (6594029502464494419626685306552393828721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_99c124b296646d8a
  have hBridge3 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge10 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6594029502464494419626685306552393828721 : Int) * (81203629860151537561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (535459131005046005791366385985429559586277808288575832089481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04AtanP2 * (q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (535459131005046005791366385985429559586277808288575832089481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535459131005046005791366385985429559586277808288575832089481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (535459131005046005791366385985429559586277808288575832089481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F04AtanP2 * (q11EdgeS001G024082F04AtanDown ^ 2)) = q11EdgeS001G024082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04AtanDown ^ 2) 2 q11EdgeS001G024082F04AtanP2 q11EdgeS001G024082F04AtanP3 q11EdgeS001G024082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_10a0258befaab4be : q11EdgeS001G024082F04AtanP4 = N3.frac (43481225079372147817281216541617128846736534456394560643672201889261045484495841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanP4_exact : (q11EdgeS001G024082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G024082F04AtanP4 = N3.frac (43481225079372147817281216541617128846736534456394560643672201889261045484495841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_10a0258befaab4be
  have hBridge2 : q11EdgeS001G024082F04AtanP3 = N3.frac (535459131005046005791366385985429559586277808288575832089481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ce1ce25cdf7bd831
  have hBridge3 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge10 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535459131005046005791366385985429559586277808288575832089481 : Int) * (81203629860151537561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (43481225079372147817281216541617128846736534456394560643672201889261045484495841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04AtanP3 * (q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (43481225079372147817281216541617128846736534456394560643672201889261045484495841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43481225079372147817281216541617128846736534456394560643672201889261045484495841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (43481225079372147817281216541617128846736534456394560643672201889261045484495841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F04AtanP3 * (q11EdgeS001G024082F04AtanDown ^ 2)) = q11EdgeS001G024082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04AtanDown ^ 2) 3 q11EdgeS001G024082F04AtanP3 q11EdgeS001G024082F04AtanP4 q11EdgeS001G024082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f231dc88703aefa2 : q11EdgeS001G024082F04AtanP5 = N3.frac (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanP5_exact : (q11EdgeS001G024082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G024082F04AtanP5 = N3.frac (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f231dc88703aefa2
  have hBridge2 : q11EdgeS001G024082F04AtanP4 = N3.frac (43481225079372147817281216541617128846736534456394560643672201889261045484495841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_10a0258befaab4be
  have hBridge3 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge10 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43481225079372147817281216541617128846736534456394560643672201889261045484495841 : Int) * (81203629860151537561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04AtanP4 * (q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F04AtanP4 * (q11EdgeS001G024082F04AtanDown ^ 2)) = q11EdgeS001G024082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04AtanDown ^ 2) 4 q11EdgeS001G024082F04AtanP4 q11EdgeS001G024082F04AtanP5 q11EdgeS001G024082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98c321c80c97b65c : q11EdgeS001G024082F04AtanP6 = N3.frac (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanP6_exact : (q11EdgeS001G024082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G024082F04AtanP6 = N3.frac (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98c321c80c97b65c
  have hBridge2 : q11EdgeS001G024082F04AtanP5 = N3.frac (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f231dc88703aefa2
  have hBridge3 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9011305669 : Int) * (9011305669 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (81203629860151537561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082F04AtanDown ^ 2) = (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanDown) := pow_two q11EdgeS001G024082F04AtanDown
  have hBridge10 : (q11EdgeS001G024082F04AtanDown ^ 2) = N3.frac (81203629860151537561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3530833307211274051345530906267548885912151727637457409867195325960355321997422852198442823059783801 : Int) * (81203629860151537561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082F04AtanP5 * (q11EdgeS001G024082F04AtanDown ^ 2)) = N3.frac (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082F04AtanP5 * (q11EdgeS001G024082F04AtanDown ^ 2)) = q11EdgeS001G024082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082F04AtanDown ^ 2) 5 q11EdgeS001G024082F04AtanP5 q11EdgeS001G024082F04AtanP6 q11EdgeS001G024082F04AtanP5_exact hBridge19
def q11EdgeS001G024082F04AtanSeries : QI := ⟨((309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Rat) / (45045 * 2 ^ 507)), ((309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082F04AtanShifted : QI := ⟨((309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Rat) / (45045 * 2 ^ 507)), ((309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082F04AtanPositive : QI := ⟨((559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G024082F04AtanValue : QI := ⟨((854543914343 : Rat) / 549755813888), ((106817989293 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_cbe5278a91e66d64 : q11EdgeS001G024082F04AtanSeries.lo = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_022140c73343bf1c : q11EdgeS001G024082F04AtanSeries.hi = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanSeries_exact : atser q11EdgeS001G024082F04AtanRatio = q11EdgeS001G024082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082F04AtanRatio q11EdgeS001G024082F04AtanDown q11EdgeS001G024082F04AtanUp q11EdgeS001G024082F04AtanH0 q11EdgeS001G024082F04AtanP6 q11EdgeS001G024082F04AtanSeries
    q11EdgeS001G024082F04AtanDown_exact q11EdgeS001G024082F04AtanUp_exact q11EdgeS001G024082F04AtanH0_exact q11EdgeS001G024082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F04AtanDown = N3.frac (9011305669) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082F04AtanUp = N3.frac (18022611339) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082F04AtanH0 = N3.frac (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c817cadf5e252a3b
  have hBridge7 : q11EdgeS001G024082F04AtanP6 = N3.frac (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_98c321c80c97b65c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9011305669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9011305669 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9011305669 : Int) * (8737006463073885451160018152266947747600519263543703897385044931360376380722643608486419205247086921996116221199529585437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (78731835870787343131894894201666051439279340386915083959763249665787475561579660665820285893753548925919362900078178933381657942353 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanH0) = N3.frac (78731835870787343131894894201666051439279340386915083959763249665787475561579660665820285893753548925919362900078178933381657942353) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9011305669 : Int) * (286716480976679020752157486859183884382851641338851018515438157593739394715166473392016697379427971941432332054390849361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2583689850420878316497285405314956742052631561982742933094591833543379206505408281956217724437896727533002109821622677188504327509 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanP6) = N3.frac (2583689850420878316497285405314956742052631561982742933094591833543379206505408281956217724437896727533002109821622677188504327509) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2583689850420878316497285405314956742052631561982742933094591833543379206505408281956217724437896727533002109821622677188504327509 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2583689850420878316497285405314956742052631561982742933094591833543379206505408281956217724437896727533002109821622677188504327509 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanP6) / (13 : Rat)) = N3.frac (2583689850420878316497285405314956742052631561982742933094591833543379206505408281956217724437896727533002109821622677188504327509) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((78731835870787343131894894201666051439279340386915083959763249665787475561579660665820285893753548925919362900078178933381657942353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2583689850420878316497285405314956742052631561982742933094591833543379206505408281956217724437896727533002109821622677188504327509 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanH0) - ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanP6) / (13 : Rat))) = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((78731835870787343131894894201666051439279340386915083959763249665787475561579660665820285893753548925919362900078178933381657942353 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2583689850420878316497285405314956742052631561982742933094591833543379206505408281956217724437896727533002109821622677188504327509 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (309338084932032163393512564659776853925592416611875341748512203028431736318272635894076664974765393733244476369149229085750360394671713673459949645438303101 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanH0) + ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanP6) / (13 : Rat))) = N3.frac (309338084932032163393512564659776853925592416611875341748512203028431736318272635894076664974765393733244476369149229085750360394671713673459949645438303101) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18022611339 : Int) * 549755813888 - (9011305669 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G024082F04AtanUp - q11EdgeS001G024082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((309338084932032163393512564659776853925592416611875341748512203028431736318272635894076664974765393733244476369149229085750360394671713673459949645438303101 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanH0) + ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F04AtanUp - q11EdgeS001G024082F04AtanDown)) = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082F04AtanSeries.lo = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe5278a91e66d64
  have hBridge52 : q11EdgeS001G024082F04AtanSeries.hi = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_022140c73343bf1c
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanH0) - ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanP6) / (13 : Rat))) = q11EdgeS001G024082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanH0) + ((q11EdgeS001G024082F04AtanDown * q11EdgeS001G024082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G024082F04AtanUp - q11EdgeS001G024082F04AtanDown)) = q11EdgeS001G024082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_04fa725b60327cff : q11EdgeS001G024082F04AtanShifted.lo = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f0f1cbec2b38572 : q11EdgeS001G024082F04AtanShifted.hi = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanShifted_exact : atanS q11EdgeS001G024082F04AtanReduced = q11EdgeS001G024082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082F04AtanReduced q11EdgeS001G024082F04AtanRatio q11EdgeS001G024082F04AtanIndex q11EdgeS001G024082F04AtanSeries q11EdgeS001G024082F04AtanShifted
    q11EdgeS001G024082F04AtanIndex_exact q11EdgeS001G024082F04AtanRatio_exact q11EdgeS001G024082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F04AtanSeries.lo = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cbe5278a91e66d64
  have hBridge5 : q11EdgeS001G024082F04AtanSeries.hi = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_022140c73343bf1c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082F04AtanSeries.lo) = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082F04AtanSeries.hi) = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082F04AtanShifted.lo = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04fa725b60327cff
  have hBridge17 : q11EdgeS001G024082F04AtanShifted.hi = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f0f1cbec2b38572
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082F04AtanSeries.lo) = q11EdgeS001G024082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082F04AtanSeries.hi) = q11EdgeS001G024082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_65b63d364fd02d65 : q11EdgeS001G024082F04AtanPositive.lo = N3.frac (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dd554b6d82f78340 : q11EdgeS001G024082F04AtanPositive.hi = N3.frac (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082F04AtanPositive_exact : atanP q11EdgeS001G024082F04AtanMagnitude = q11EdgeS001G024082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082F04AtanMagnitude q11EdgeS001G024082F04AtanReduced q11EdgeS001G024082F04AtanShifted q11EdgeS001G024082F04AtanPositive
    q11EdgeS001G024082F04AtanReduced_exact q11EdgeS001G024082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F04AtanMagnitude = N3.frac (8646328693313326183429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (8646328693313326183429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8504602660038326183428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082F04AtanShifted.lo = N3.frac (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_04fa725b60327cff
  have hBridge24 : q11EdgeS001G024082F04AtanShifted.hi = N3.frac (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3f0f1cbec2b38572
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (309338084949197588619218603485775883126768341446158252312030711999434022114943152248463425516552404037504119416133409275247889853695816952814629920294484861 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F04AtanShifted.hi) = N3.frac (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (309338084932032163393494659689113437238859090424016509098289778291707195909746290372670209356864311253850519780318874461428556690050649828307033310448665731 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F04AtanShifted.lo) = N3.frac (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082F04AtanPositive.lo = N3.frac (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65b63d364fd02d65
  have hBridge46 : q11EdgeS001G024082F04AtanPositive.hi = N3.frac (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd554b6d82f78340
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082F04AtanShifted.hi) = q11EdgeS001G024082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082F04AtanShifted.lo) = q11EdgeS001G024082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082F04AtanValue_exact : atanI q11EdgeS001G024082F04AtanArgument = q11EdgeS001G024082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082F04AtanArgument q11EdgeS001G024082F04AtanMagnitude q11EdgeS001G024082F04AtanPositive q11EdgeS001G024082F04AtanValue
    q11EdgeS001G024082F04AtanMagnitude_exact q11EdgeS001G024082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F04AtanArgument = N3.frac (8646328693313326183429) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (8646328693313326183429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8646328693313326183429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082F04AtanPositive.lo = N3.frac (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65b63d364fd02d65
  have hBridge10 : q11EdgeS001G024082F04AtanPositive.hi = N3.frac (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dd554b6d82f78340
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1709087828686 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 134492733864418643809689955370410632471412686964851144488867876687658827904341012175794553074905088283323286631651710006904235073425020590482811155344465742201263275114496 rfl
  have hInt13 : (559563051747898835787700295261038477740152466972097544513403523753004378037290095578967136145387714497860760075781222373387251013465142539372981991049435494282926507132471 : Int) * 1099511627776 < ((1709087828686 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 225492324564980063550525205502634298709248057576188536766685979942932839232008024261502569261082101069366387895999518993608927331627243887269101748130734257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G024082F04AtanPositive.lo) = N3.frac (1709087828686) 1099511627776 := root129_rdn_cert (1709087828686 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1709087828688 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 134492735843832926103790425197274534852194640885814693111294540219388335255108797551062930267473510452120255988003701852866201525132132244507002864486207210190240871350271 rfl
  have hInt17 : (559563051748226240292859518187246568343602202502074298390149969674419576027864985182932190431380893334520619093600809329020239279513989182813574166635293647611932653681097 : Int) * 1099511627776 ≤ (1709087828688 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 225492322585565781256424735675770396328466103655224988144259316411203331881240238886234192068513678900569418539647527147646960879920132233244910038988992789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G024082F04AtanPositive.hi) = N3.frac (1709087828688) 1099511627776 := root129_rup_cert (1709087828688 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082F04AtanValue.lo = N3.frac (854543914343) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G024082F04AtanValue.hi = N3.frac (106817989293) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709087828686 : Int) * 549755813888 = (854543914343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082F04AtanPositive.lo) = q11EdgeS001G024082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709087828688 : Int) * 68719476736 = (106817989293 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082F04AtanPositive.hi) = q11EdgeS001G024082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082F04 : EV := ⟨⟨((453859135341 : Rat) / 68719476736), ((1815436541423 : Rat) / 274877906944)⟩, ⟨((4247803098527 : Rat) / 2199023255552), ((4247803098595 : Rat) / 2199023255552)⟩, ⟨((854543914343 : Rat) / 549755813888), ((106817989293 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G024082F04AtU_exact : edge q11EdgeS001G024082F04U q11EdgeS001G024082Y = q11EdgeS001G024082F04 := by
  refine q11Edge082_exact q11EdgeS001G024082F04U q11EdgeS001G024082Y q11EdgeS001G024082F04LogArgument q11EdgeS001G024082F04AtanArgument q11EdgeS001G024082F04LogValue q11EdgeS001G024082F04AtanValue q11EdgeS001G024082F04
    q11EdgeS001G024082F04LogArgument_exact q11EdgeS001G024082F04AtanArgument_exact q11EdgeS001G024082F04LogValue_exact q11EdgeS001G024082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082F04U = N3.frac (8646328693313326183429) (1253064208311491605000) := rfl
  have hBridge5 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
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
  have hInt17 : 0 < (1253064208311491605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253064208311491604999 rfl
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (8646328693313326183429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8646328693313326183429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082F04LogValue.lo = N3.frac (4247803098527) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082F04LogValue.hi = N3.frac (4247803098595) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4247803098527 : Int) * (2199023255552 : Int) = (4247803098527 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.lo) = N3.frac (4247803098527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247803098595 : Int) * (2199023255552 : Int) = (4247803098595 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.hi) = N3.frac (4247803098595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082F04AtanValue.lo = N3.frac (854543914343) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G024082F04AtanValue.hi = N3.frac (106817989293) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4247803098527 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048779842975 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.lo) - (1 : Rat)) = N3.frac (2048779842975) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110220693391073030644808705638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8646328693313326183429 : Int) * (2048779842975 : Int) * (110220693391073030644808705638400 : Int) = (708576957703868534022424906682451 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.lo) - (1 : Rat))) = N3.frac (708576957703868534022424906682451) (110220693391073030644808705638400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (854543914343 : Int) * (2152747917794395129781420032 : Int) = (378472247622264899260390625 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.lo) = N3.frac (378472247622264899260390625) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110220693391073030644808705638400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3800713565209414849820989849600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((708576957703868534022424906682451 : Int) * 2152747917794395129781420032 + (378472247622264899260390625 : Int) * 110220693391073030644808705638400) * (3800713565209414849820989849600 : Int) = (25101887475245810236708858851119 : Int) * 110220693391073030644808705638400 * 2152747917794395129781420032 := rfl
  have hBridge57 : ((q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.lo)) = N3.frac (25101887475245810236708858851119) (3800713565209414849820989849600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247803098595 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048779843043 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048779843043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8646328693313326183429 : Int) * (2048779843043 : Int) * (2755517334776825766120217640960000 : Int) = (17714423943184663701705928847534447 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.hi) - (1 : Rat))) = N3.frac (17714423943184663701705928847534447) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (269093489724299391222677504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (106817989293 : Int) * (269093489724299391222677504 : Int) = (47309030952838474139296875 : Int) * 250612841662298321 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.hi) = N3.frac (47309030952838474139296875) (269093489724299391222677504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (269093489724299391222677504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17714423943184663701705928847534447 : Int) * 269093489724299391222677504 + (47309030952838474139296875 : Int) * 2755517334776825766120217640960000) * (2755517334776825766120217640960000 : Int) = (18198868420141729676892328847534447 : Int) * 2755517334776825766120217640960000 * 269093489724299391222677504 := rfl
  have hBridge77 : ((q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.hi)) = N3.frac (18198868420141729676892328847534447) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3800713565209414849820989849600 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7261746165456 : Int) * 3800713565209414849820989849600 ≤ (25101887475245810236708858851119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436625770644116038178773663744 rfl
  have hInt80 : (25101887475245810236708858851119 : Int) * 1099511627776 < ((7261746165456 : Int)+1) * 3800713565209414849820989849600 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2364087794565298811642216185855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.lo))) = N3.frac (7261746165456) 1099511627776 := root129_rdn_cert (7261746165456 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755517334776825766120217640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7261746165692 : Int)-1) * 2755517334776825766120217640960000 < (18198868420141729676892328847534447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 576545336587036644384636898639871 rfl
  have hInt84 : (18198868420141729676892328847534447 : Int) * 1099511627776 ≤ (7261746165692 : Int) * 2755517334776825766120217640960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2178971998189789121735580742320128 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.hi))) = N3.frac (7261746165692) 1099511627776 := root129_rup_cert (7261746165692 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082F04.g.lo = N3.frac (453859135341) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7261746165456 : Int) * 68719476736 = (453859135341 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.lo))) = q11EdgeS001G024082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082F04.g.hi = N3.frac (1815436541423) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7261746165692 : Int) * 274877906944 = (1815436541423 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082F04AtanValue.hi))) = q11EdgeS001G024082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082F04.l.lo = N3.frac (4247803098527) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4247803098527 : Int) * 2199023255552 = (4247803098527 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.lo) = q11EdgeS001G024082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082F04.l.hi = N3.frac (4247803098595) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247803098595 : Int) * 2199023255552 = (4247803098595 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082F04LogValue.hi) = q11EdgeS001G024082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082F04.a.lo = N3.frac (854543914343) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (854543914343 : Int) * 549755813888 = (854543914343 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G024082F04AtanValue.lo = q11EdgeS001G024082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082F04.a.hi = N3.frac (106817989293) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (106817989293 : Int) * 68719476736 = (106817989293 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G024082F04AtanValue.hi = q11EdgeS001G024082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082F04_exact : edge (q11EdgeS001G024082X + frequencyEdge 4) q11EdgeS001G024082Y = q11EdgeS001G024082F04 := by
  rw [q11EdgeS001G024082F04U_exact]
  exact q11EdgeS001G024082F04AtU_exact

end Li2Lean.P0.Q11Data
end
