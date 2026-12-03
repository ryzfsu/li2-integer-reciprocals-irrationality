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
def q11EdgeS001G024082P04U : Rat := ((2067741599677995257179 : Rat) / 1253064208311491605000)
def q11EdgeS001G024082P04LogArgument : Rat := ((4295641591546781203072745947199218351038041 : Rat) / 1570169910151305226732974699985476025000000)
def q11EdgeS001G024082P04AtanArgument : Rat := ((2067741599677995257179 : Rat) / 141726033275000000000)
theorem q11EdgeS001G024082P04U_exact : q11EdgeS001G024082X - pinnedEdge 4 = q11EdgeS001G024082P04U := by
  have hBridge1 : q11EdgeS001G024082X = N3.frac (3007539755911613960929) (1253064208311491605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007539755911613960929 : Int) * 32 - (24 : Int) * 1253064208311491605000) * (1253064208311491605000 : Int) = (2067741599677995257179 : Int) * 1253064208311491605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G024082X - pinnedEdge 4) = N3.frac (2067741599677995257179) (1253064208311491605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G024082P04U = N3.frac (2067741599677995257179) (1253064208311491605000) := rfl
  have hInt9 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2067741599677995257179 : Int) * 1253064208311491605000 = (2067741599677995257179 : Int) * 1253064208311491605000 := rfl
  have hBridge12 : (q11EdgeS001G024082X - pinnedEdge 4) = q11EdgeS001G024082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G024082P04LogArgument_exact : q11EdgeS001G024082P04U ^ 2 + q11EdgeS001G024082Y ^ 2 = q11EdgeS001G024082P04LogArgument := by
  have hBridge1 : q11EdgeS001G024082P04U = N3.frac (2067741599677995257179) (1253064208311491605000) := rfl
  have hInt2 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2067741599677995257179 : Int) * (2067741599677995257179 : Int) * (1570169910151305226732974699985476025000000 : Int) = (4275555323038914795847120947199218351038041 : Int) * 1253064208311491605000 * 1253064208311491605000 := rfl
  have hBridge6 : (q11EdgeS001G024082P04U * q11EdgeS001G024082P04U) = N3.frac (4275555323038914795847120947199218351038041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04U ^ 2) = (q11EdgeS001G024082P04U * q11EdgeS001G024082P04U) := pow_two q11EdgeS001G024082P04U
  have hBridge8 : (q11EdgeS001G024082P04U ^ 2) = N3.frac (4275555323038914795847120947199218351038041) (1570169910151305226732974699985476025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4275555323038914795847120947199218351038041 : Int) * 62806796406052209069318987999419041 + (803450740314656289025000000000000 : Int) * 1570169910151305226732974699985476025000000) * (1570169910151305226732974699985476025000000 : Int) = (4295641591546781203072745947199218351038041 : Int) * 1570169910151305226732974699985476025000000 * 62806796406052209069318987999419041 := rfl
  have hBridge21 : ((q11EdgeS001G024082P04U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = N3.frac (4295641591546781203072745947199218351038041) (1570169910151305226732974699985476025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G024082P04LogArgument = N3.frac (4295641591546781203072745947199218351038041) (1570169910151305226732974699985476025000000) := rfl
  have hInt23 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4295641591546781203072745947199218351038041 : Int) * 1570169910151305226732974699985476025000000 = (4295641591546781203072745947199218351038041 : Int) * 1570169910151305226732974699985476025000000 := rfl
  have hBridge26 : ((q11EdgeS001G024082P04U ^ 2) + (q11EdgeS001G024082Y ^ 2)) = q11EdgeS001G024082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G024082P04AtanArgument_exact : q11EdgeS001G024082P04U / q11EdgeS001G024082Y = q11EdgeS001G024082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G024082P04U = N3.frac (2067741599677995257179) (1253064208311491605000) := rfl
  have hBridge2 : q11EdgeS001G024082Y = N3.frac (28345206655000000) (250612841662298321) := rfl
  have hInt3 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28345206655000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2067741599677995257179 : Int) * 250612841662298321 * (141726033275000000000 : Int) = (2067741599677995257179 : Int) * 1253064208311491605000 * (28345206655000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G024082P04U / q11EdgeS001G024082Y) = N3.frac (2067741599677995257179) (141726033275000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G024082P04AtanArgument = N3.frac (2067741599677995257179) (141726033275000000000) := rfl
  have hInt10 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2067741599677995257179 : Int) * 141726033275000000000 = (2067741599677995257179 : Int) * 141726033275000000000 := rfl
  have hBridge13 : (q11EdgeS001G024082P04U / q11EdgeS001G024082Y) = q11EdgeS001G024082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G024082P04LogK : Int := 2
def q11EdgeS001G024082P04LogDown : Rat := ((752005857475 : Rat) / 1099511627776)
def q11EdgeS001G024082P04LogUp : Rat := ((188001464369 : Rat) / 274877906944)
def q11EdgeS001G024082P04LogY : Rat := ((-347505770301 : Rat) / 1851517485251)
theorem q11EdgeS001G024082P04LogK_exact : logRed q11EdgeS001G024082P04LogArgument = q11EdgeS001G024082P04LogK := by
  have hBridge1 : q11EdgeS001G024082P04LogArgument = N3.frac (4295641591546781203072745947199218351038041) (1570169910151305226732974699985476025000000) := rfl
  have hInt2 : (1570169910151305226732974699985476025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (730203059464434448475449635166614747699561 : Int) * 4295641591546781203072745947199218351038041 + (-1997675928083396592581491597660748913336206 : Int) * 1570169910151305226732974699985476025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G024082P04LogArgument.num = (4295641591546781203072745947199218351038041 : Int) ∧ q11EdgeS001G024082P04LogArgument.den = (1570169910151305226732974699985476025000000 : Nat) := N3.canonical hInt2 (730203059464434448475449635166614747699561) (-1997675928083396592581491597660748913336206) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4295641591546781203072745947199218351038041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4295641591546781203072745947199218351038041 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4295641591546781203072745947199218351038041 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570169910151305226732974699985476025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570169910151305226732974699985476025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570169910151305226732974699985476025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3140339820302610453465949399970952050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4295641591546781203072745947199218351038041 : Int) * 1 * (3140339820302610453465949399970952050000000 : Int) = (4295641591546781203072745947199218351038041 : Int) * 1570169910151305226732974699985476025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G024082P04LogArgument / pow2z (1 : Int)) = N3.frac (4295641591546781203072745947199218351038041) (3140339820302610453465949399970952050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3140339820302610453465949399970952050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140339820302610453465949399970952049999999 rfl
  have hInt41 : (4 : Int) * 3140339820302610453465949399970952050000000 < (4295641591546781203072745947199218351038041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 325565493429901795354440241713846853114122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G024082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G024082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G024082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4295641591546781203072745947199218351038041 : Int) - (Nat.log2 1570169910151305226732974699985476025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G024082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G024082P04LogDown_exact : rdn (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK) = q11EdgeS001G024082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogArgument = N3.frac (4295641591546781203072745947199218351038041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4295641591546781203072745947199218351038041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (4295641591546781203072745947199218351038041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK) = N3.frac (4295641591546781203072745947199218351038041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6280679640605220906931898799941904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752005857475 : Int) * 6280679640605220906931898799941904100000000 ≤ (4295641591546781203072745947199218351038041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4784746164714780866884444399968891708226816 rfl
  have hInt18 : (4295641591546781203072745947199218351038041 : Int) * 1099511627776 < ((752005857475 : Int)+1) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1495933475890440040047454399973012391773183 rfl
  have hBridge19 : (rdn (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK)) = N3.frac (752005857475) 1099511627776 := root129_rdn_cert (752005857475 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P04LogDown = N3.frac (752005857475) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752005857475 : Int) * 1099511627776 = (752005857475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK)) = q11EdgeS001G024082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P04LogUp_exact : rup (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK) = q11EdgeS001G024082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G024082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G024082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G024082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogArgument = N3.frac (4295641591546781203072745947199218351038041) (1570169910151305226732974699985476025000000) := rfl
  have hInt10 : (1570169910151305226732974699985476025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6280679640605220906931898799941904100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4295641591546781203072745947199218351038041 : Int) * 1 * (6280679640605220906931898799941904100000000 : Int) = (4295641591546781203072745947199218351038041 : Int) * 1570169910151305226732974699985476025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK) = N3.frac (4295641591546781203072745947199218351038041) (6280679640605220906931898799941904100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6280679640605220906931898799941904100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752005857476 : Int)-1) * 6280679640605220906931898799941904100000000 < (4295641591546781203072745947199218351038041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4784746164714780866884444399968891708226815 rfl
  have hInt18 : (4295641591546781203072745947199218351038041 : Int) * 1099511627776 ≤ (752005857476 : Int) * 6280679640605220906931898799941904100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1495933475890440040047454399973012391773184 rfl
  have hBridge19 : (rup (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK)) = N3.frac (752005857476) 1099511627776 := root129_rup_cert (752005857476 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G024082P04LogUp = N3.frac (188001464369) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752005857476 : Int) * 274877906944 = (188001464369 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G024082P04LogArgument / pow2z q11EdgeS001G024082P04LogK)) = q11EdgeS001G024082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G024082P04LogY_exact : logCoordinate q11EdgeS001G024082P04LogDown = q11EdgeS001G024082P04LogY := by
  have hBridge1 : q11EdgeS001G024082P04LogDown = N3.frac (752005857475) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752005857475 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347505770301 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G024082P04LogDown - (1 : Rat)) = N3.frac (-347505770301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752005857475 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851517485251 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G024082P04LogDown + (1 : Rat)) = N3.frac (1851517485251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347505770301 : Int) * 1099511627776 * (1851517485251 : Int) = (-347505770301 : Int) * 1099511627776 * (1851517485251 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G024082P04LogDown - (1 : Rat)) / (q11EdgeS001G024082P04LogDown + (1 : Rat))) = N3.frac (-347505770301) (1851517485251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G024082P04LogDown = ((q11EdgeS001G024082P04LogDown - (1 : Rat)) / (q11EdgeS001G024082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G024082P04LogDown = N3.frac (-347505770301) (1851517485251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt23 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347505770301 : Int) * 1851517485251 = (-347505770301 : Int) * 1851517485251 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G024082P04LogDown = q11EdgeS001G024082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G024082P04LogH0 : Rat := ((26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716 : Rat) / 26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055)
def q11EdgeS001G024082P04LogH1 : Rat := ((7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183 : Rat) / 22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165)
def q11EdgeS001G024082P04LogH2 : Rat := ((454623976897693892801222564245291060045097457615442954937208098259104847776 : Rat) / 2215795092200612214629516318698712748692952348498090620855066308545102945055)
def q11EdgeS001G024082P04LogH3 : Rat := ((18987965776669222183921395271647700399565783489953 : Rat) / 129271847686085484560402977304379321016691034726011)
def q11EdgeS001G024082P04LogH4 : Rat := ((38796129323624479390538420 : Rat) / 339383582820828513250767099)
def q11EdgeS001G024082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P04LogP1 : Rat := ((120760260392491373630601 : Rat) / 3428116998190187002533001)
def q11EdgeS001G024082P04LogP2 : Rat := ((14583040490062320808826519806956034008003621201 : Rat) / 11751986153280498596400270664034483728790094066001)
def q11EdgeS001G024082P04LogP3 : Rat := ((1761051766894170870732533892679741317586040332396588535633490505971801 : Rat) / 40287183494556585720536660339976595430780951790874374924637569246274599001)
def q11EdgeS001G024082P04LogP4 : Rat := ((212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401 : Rat) / 138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001)
def q11EdgeS001G024082P04LogP5 : Rat := ((25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001 : Rat) / 473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001)
def q11EdgeS001G024082P04LogP6 : Rat := ((3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601 : Rat) / 1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001)
theorem q11EdgeS001G024082P04LogH6_exact : hsum (q11EdgeS001G024082P04LogY ^ 2) 6 0 = q11EdgeS001G024082P04LogH6 := by
  have hBridge1 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt2 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge6 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge8 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G024082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G024082P04LogH5_exact : hsum (q11EdgeS001G024082P04LogY ^ 2) 5 1 = q11EdgeS001G024082P04LogH5 := by
  have hBridge1 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt2 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge6 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge8 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120760260392491373630601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3428116998190187002533001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH6)) = q11EdgeS001G024082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 5 0 q11EdgeS001G024082P04LogH6 q11EdgeS001G024082P04LogH5 q11EdgeS001G024082P04LogH6_exact hBridge32
theorem q11EdgeS001G024082P04LogH4_exact : hsum (q11EdgeS001G024082P04LogY ^ 2) 4 2 = q11EdgeS001G024082P04LogH4 := by
  have hBridge1 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt2 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge6 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge8 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogH4 = N3.frac (38796129323624479390538420) (339383582820828513250767099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37709286980092057027863011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120760260392491373630601 : Int) * (1 : Int) * (37709286980092057027863011 : Int) = (120760260392491373630601 : Int) * 3428116998190187002533001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH5) = N3.frac (120760260392491373630601) (37709286980092057027863011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37709286980092057027863011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (339383582820828513250767099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37709286980092057027863011 + (120760260392491373630601 : Int) * 9) * (339383582820828513250767099 : Int) = (38796129323624479390538420 : Int) * 9 * 37709286980092057027863011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH5)) = N3.frac (38796129323624479390538420) (339383582820828513250767099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (339383582820828513250767099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (339383582820828513250767099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38796129323624479390538420 : Int) * 339383582820828513250767099 = (38796129323624479390538420 : Int) * 339383582820828513250767099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH5)) = q11EdgeS001G024082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 4 1 q11EdgeS001G024082P04LogH5 q11EdgeS001G024082P04LogH4 q11EdgeS001G024082P04LogH5_exact hBridge32
theorem q11EdgeS001G024082P04LogH3_exact : hsum (q11EdgeS001G024082P04LogY ^ 2) 3 3 = q11EdgeS001G024082P04LogH3 := by
  have hBridge1 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt2 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge6 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge8 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogH3 = N3.frac (18987965776669222183921395271647700399565783489953) (129271847686085484560402977304379321016691034726011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P04LogH4 = N3.frac (38796129323624479390538420) (339383582820828513250767099) := rfl
  have hInt19 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (339383582820828513250767099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (129271847686085484560402977304379321016691034726011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120760260392491373630601 : Int) * (38796129323624479390538420 : Int) * (129271847686085484560402977304379321016691034726011 : Int) = (520558964371295818149541371022083111467064243380 : Int) * 3428116998190187002533001 * 339383582820828513250767099 := rfl
  have hBridge23 : ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH4) = N3.frac (520558964371295818149541371022083111467064243380) (129271847686085484560402977304379321016691034726011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (129271847686085484560402977304379321016691034726011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (129271847686085484560402977304379321016691034726011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 129271847686085484560402977304379321016691034726011 + (520558964371295818149541371022083111467064243380 : Int) * 7) * (129271847686085484560402977304379321016691034726011 : Int) = (18987965776669222183921395271647700399565783489953 : Int) * 7 * 129271847686085484560402977304379321016691034726011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH4)) = N3.frac (18987965776669222183921395271647700399565783489953) (129271847686085484560402977304379321016691034726011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (129271847686085484560402977304379321016691034726011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (129271847686085484560402977304379321016691034726011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18987965776669222183921395271647700399565783489953 : Int) * 129271847686085484560402977304379321016691034726011 = (18987965776669222183921395271647700399565783489953 : Int) * 129271847686085484560402977304379321016691034726011 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH4)) = q11EdgeS001G024082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 3 2 q11EdgeS001G024082P04LogH4 q11EdgeS001G024082P04LogH3 q11EdgeS001G024082P04LogH4_exact hBridge32
theorem q11EdgeS001G024082P04LogH2_exact : hsum (q11EdgeS001G024082P04LogY ^ 2) 2 4 = q11EdgeS001G024082P04LogH2 := by
  have hBridge1 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt2 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge6 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge8 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogH2 = N3.frac (454623976897693892801222564245291060045097457615442954937208098259104847776) (2215795092200612214629516318698712748692952348498090620855066308545102945055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P04LogH3 = N3.frac (18987965776669222183921395271647700399565783489953) (129271847686085484560402977304379321016691034726011) := rfl
  have hInt19 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (129271847686085484560402977304379321016691034726011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443159018440122442925903263739742549738590469699618124171013261709020589011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120760260392491373630601 : Int) * (18987965776669222183921395271647700399565783489953 : Int) * (443159018440122442925903263739742549738590469699618124171013261709020589011 : Int) = (2292991691514289975063860101109702061301397583164966153238967310016851753 : Int) * 3428116998190187002533001 * 129271847686085484560402977304379321016691034726011 := rfl
  have hBridge23 : ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH3) = N3.frac (2292991691514289975063860101109702061301397583164966153238967310016851753) (443159018440122442925903263739742549738590469699618124171013261709020589011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443159018440122442925903263739742549738590469699618124171013261709020589011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2215795092200612214629516318698712748692952348498090620855066308545102945055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443159018440122442925903263739742549738590469699618124171013261709020589011 + (2292991691514289975063860101109702061301397583164966153238967310016851753 : Int) * 5) * (2215795092200612214629516318698712748692952348498090620855066308545102945055 : Int) = (454623976897693892801222564245291060045097457615442954937208098259104847776 : Int) * 5 * 443159018440122442925903263739742549738590469699618124171013261709020589011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH3)) = N3.frac (454623976897693892801222564245291060045097457615442954937208098259104847776) (2215795092200612214629516318698712748692952348498090620855066308545102945055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2215795092200612214629516318698712748692952348498090620855066308545102945055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2215795092200612214629516318698712748692952348498090620855066308545102945055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (454623976897693892801222564245291060045097457615442954937208098259104847776 : Int) * 2215795092200612214629516318698712748692952348498090620855066308545102945055 = (454623976897693892801222564245291060045097457615442954937208098259104847776 : Int) * 2215795092200612214629516318698712748692952348498090620855066308545102945055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH3)) = q11EdgeS001G024082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 2 3 q11EdgeS001G024082P04LogH3 q11EdgeS001G024082P04LogH2 q11EdgeS001G024082P04LogH3_exact hBridge32
theorem q11EdgeS001G024082P04LogH1_exact : hsum (q11EdgeS001G024082P04LogY ^ 2) 1 5 = q11EdgeS001G024082P04LogH1 := by
  have hBridge1 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt2 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge6 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge8 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogH1 = N3.frac (7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183) (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P04LogH2 = N3.frac (454623976897693892801222564245291060045097457615442954937208098259104847776) (2215795092200612214629516318698712748692952348498090620855066308545102945055) := rfl
  have hInt19 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2215795092200612214629516318698712748692952348498090620855066308545102945055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7596004820079311385790838184252429174886743775006148847353429459347154592342676853312229589927260055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120760260392491373630601 : Int) * (454623976897693892801222564245291060045097457615442954937208098259104847776 : Int) * (7596004820079311385790838184252429174886743775006148847353429459347154592342676853312229589927260055 : Int) = (54900509830835497073070256151057379000280327884350402067178546876112926883483517184848012560393376 : Int) * 3428116998190187002533001 * 2215795092200612214629516318698712748692952348498090620855066308545102945055 := rfl
  have hBridge23 : ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH2) = N3.frac (54900509830835497073070256151057379000280327884350402067178546876112926883483517184848012560393376) (7596004820079311385790838184252429174886743775006148847353429459347154592342676853312229589927260055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7596004820079311385790838184252429174886743775006148847353429459347154592342676853312229589927260055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7596004820079311385790838184252429174886743775006148847353429459347154592342676853312229589927260055 + (54900509830835497073070256151057379000280327884350402067178546876112926883483517184848012560393376 : Int) * 3) * (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 : Int) = (7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183 : Int) * 3 * 7596004820079311385790838184252429174886743775006148847353429459347154592342676853312229589927260055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH2)) = N3.frac (7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183) (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183 : Int) * 22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 = (7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183 : Int) * 22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH2)) = q11EdgeS001G024082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 1 4 q11EdgeS001G024082P04LogH2 q11EdgeS001G024082P04LogH1 q11EdgeS001G024082P04LogH2_exact hBridge32
theorem q11EdgeS001G024082P04LogH0_exact : hsum (q11EdgeS001G024082P04LogY ^ 2) 0 6 = q11EdgeS001G024082P04LogH0 := by
  have hBridge1 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt2 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge6 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge8 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G024082P04LogH0 = N3.frac (26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716) (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G024082P04LogH1 = N3.frac (7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183) (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165) := rfl
  have hInt19 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120760260392491373630601 : Int) * (7760706349571817877010048952705601311887584758659200053554965099975493372993127404866773627608440183 : Int) * (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) = (312394973201317970329183826513804430394977743182062168772319138086892856459735083650985546611354804170049096719183748946661 : Int) * 3428116998190187002533001 * 22788014460237934157372514552757287524660231325018446542060288378041463777028030559936688769781780165 := rfl
  have hBridge23 : ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH1) = N3.frac (312394973201317970329183826513804430394977743182062168772319138086892856459735083650985546611354804170049096719183748946661) (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 + (312394973201317970329183826513804430394977743182062168772319138086892856459735083650985546611354804170049096719183748946661 : Int) * 1) * (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) = (26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716 : Int) * 1 * 26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH1)) = N3.frac (26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716) (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716 : Int) * 26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 = (26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716 : Int) * 26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G024082P04LogY ^ 2) * q11EdgeS001G024082P04LogH1)) = q11EdgeS001G024082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 0 5 q11EdgeS001G024082P04LogH1 q11EdgeS001G024082P04LogH0 q11EdgeS001G024082P04LogH1_exact hBridge32
theorem q11EdgeS001G024082P04LogP0_exact : (q11EdgeS001G024082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P04LogP0 := by
  have hBridge1 : q11EdgeS001G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G024082P04LogP1_exact : (q11EdgeS001G024082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P04LogP1 := by
  have hBridge1 : q11EdgeS001G024082P04LogP1 = N3.frac (120760260392491373630601) (3428116998190187002533001) := rfl
  have hBridge2 : q11EdgeS001G024082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt4 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge8 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge10 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120760260392491373630601 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1 * 3428116998190187002533001 := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogP0 * (q11EdgeS001G024082P04LogY ^ 2)) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120760260392491373630601 : Int) * 3428116998190187002533001 = (120760260392491373630601 : Int) * 3428116998190187002533001 := rfl
  have hBridge19 : (q11EdgeS001G024082P04LogP0 * (q11EdgeS001G024082P04LogY ^ 2)) = q11EdgeS001G024082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 0 q11EdgeS001G024082P04LogP0 q11EdgeS001G024082P04LogP1 q11EdgeS001G024082P04LogP0_exact hBridge19
theorem q11EdgeS001G024082P04LogP2_exact : (q11EdgeS001G024082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P04LogP2 := by
  have hBridge1 : q11EdgeS001G024082P04LogP2 = N3.frac (14583040490062320808826519806956034008003621201) (11751986153280498596400270664034483728790094066001) := rfl
  have hBridge2 : q11EdgeS001G024082P04LogP1 = N3.frac (120760260392491373630601) (3428116998190187002533001) := rfl
  have hBridge3 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt4 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge8 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge10 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge9.trans hBridge8
  have hInt11 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11751986153280498596400270664034483728790094066001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120760260392491373630601 : Int) * (120760260392491373630601 : Int) * (11751986153280498596400270664034483728790094066001 : Int) = (14583040490062320808826519806956034008003621201 : Int) * 3428116998190187002533001 * 3428116998190187002533001 := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogP1 * (q11EdgeS001G024082P04LogY ^ 2)) = N3.frac (14583040490062320808826519806956034008003621201) (11751986153280498596400270664034483728790094066001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11751986153280498596400270664034483728790094066001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11751986153280498596400270664034483728790094066001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14583040490062320808826519806956034008003621201 : Int) * 11751986153280498596400270664034483728790094066001 = (14583040490062320808826519806956034008003621201 : Int) * 11751986153280498596400270664034483728790094066001 := rfl
  have hBridge19 : (q11EdgeS001G024082P04LogP1 * (q11EdgeS001G024082P04LogY ^ 2)) = q11EdgeS001G024082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 1 q11EdgeS001G024082P04LogP1 q11EdgeS001G024082P04LogP2 q11EdgeS001G024082P04LogP1_exact hBridge19
theorem q11EdgeS001G024082P04LogP3_exact : (q11EdgeS001G024082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P04LogP3 := by
  have hBridge1 : q11EdgeS001G024082P04LogP3 = N3.frac (1761051766894170870732533892679741317586040332396588535633490505971801) (40287183494556585720536660339976595430780951790874374924637569246274599001) := rfl
  have hBridge2 : q11EdgeS001G024082P04LogP2 = N3.frac (14583040490062320808826519806956034008003621201) (11751986153280498596400270664034483728790094066001) := rfl
  have hBridge3 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt4 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge8 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge10 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge9.trans hBridge8
  have hInt11 : (11751986153280498596400270664034483728790094066001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40287183494556585720536660339976595430780951790874374924637569246274599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14583040490062320808826519806956034008003621201 : Int) * (120760260392491373630601 : Int) * (40287183494556585720536660339976595430780951790874374924637569246274599001 : Int) = (1761051766894170870732533892679741317586040332396588535633490505971801 : Int) * 11751986153280498596400270664034483728790094066001 * 3428116998190187002533001 := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogP2 * (q11EdgeS001G024082P04LogY ^ 2)) = N3.frac (1761051766894170870732533892679741317586040332396588535633490505971801) (40287183494556585720536660339976595430780951790874374924637569246274599001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40287183494556585720536660339976595430780951790874374924637569246274599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40287183494556585720536660339976595430780951790874374924637569246274599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1761051766894170870732533892679741317586040332396588535633490505971801 : Int) * 40287183494556585720536660339976595430780951790874374924637569246274599001 = (1761051766894170870732533892679741317586040332396588535633490505971801 : Int) * 40287183494556585720536660339976595430780951790874374924637569246274599001 := rfl
  have hBridge19 : (q11EdgeS001G024082P04LogP2 * (q11EdgeS001G024082P04LogY ^ 2)) = q11EdgeS001G024082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 2 q11EdgeS001G024082P04LogP2 q11EdgeS001G024082P04LogP3 q11EdgeS001G024082P04LogP2_exact hBridge19
theorem q11EdgeS001G024082P04LogP4_exact : (q11EdgeS001G024082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P04LogP4 := by
  have hBridge1 : q11EdgeS001G024082P04LogP4 = N3.frac (212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401) (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001) := rfl
  have hBridge2 : q11EdgeS001G024082P04LogP3 = N3.frac (1761051766894170870732533892679741317586040332396588535633490505971801) (40287183494556585720536660339976595430780951790874374924637569246274599001) := rfl
  have hBridge3 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt4 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge8 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge10 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge9.trans hBridge8
  have hInt11 : (40287183494556585720536660339976595430780951790874374924637569246274599001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1761051766894170870732533892679741317586040332396588535633490505971801 : Int) * (120760260392491373630601 : Int) * (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 : Int) = (212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401 : Int) * 40287183494556585720536660339976595430780951790874374924637569246274599001 * 3428116998190187002533001 := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogP3 * (q11EdgeS001G024082P04LogY ^ 2)) = N3.frac (212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401) (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401 : Int) * 138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 = (212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401 : Int) * 138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 := rfl
  have hBridge19 : (q11EdgeS001G024082P04LogP3 * (q11EdgeS001G024082P04LogY ^ 2)) = q11EdgeS001G024082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 3 q11EdgeS001G024082P04LogP3 q11EdgeS001G024082P04LogP4 q11EdgeS001G024082P04LogP3_exact hBridge19
theorem q11EdgeS001G024082P04LogP5_exact : (q11EdgeS001G024082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P04LogP5 := by
  have hBridge1 : q11EdgeS001G024082P04LogP5 = N3.frac (25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001) (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001) := rfl
  have hBridge2 : q11EdgeS001G024082P04LogP4 = N3.frac (212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401) (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001) := rfl
  have hBridge3 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt4 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge8 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge10 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge9.trans hBridge8
  have hInt11 : (138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212665069934797093856977259344466446806145727192610024982907612725155482058611620329096682401 : Int) * (120760260392491373630601 : Int) * (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 : Int) = (25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001 : Int) * 138109178546896570650742512440953257725213523181929979042789626533584628951685033696585992544132001 * 3428116998190187002533001 := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogP4 * (q11EdgeS001G024082P04LogY ^ 2)) = N3.frac (25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001) (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001 : Int) * 473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 = (25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001 : Int) * 473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 := rfl
  have hBridge19 : (q11EdgeS001G024082P04LogP4 * (q11EdgeS001G024082P04LogY ^ 2)) = q11EdgeS001G024082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 4 q11EdgeS001G024082P04LogP4 q11EdgeS001G024082P04LogP5 q11EdgeS001G024082P04LogP4_exact hBridge19
theorem q11EdgeS001G024082P04LogP6_exact : (q11EdgeS001G024082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P04LogP6 := by
  have hBridge1 : q11EdgeS001G024082P04LogP6 = N3.frac (3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601) (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001) := rfl
  have hBridge2 : q11EdgeS001G024082P04LogP5 = N3.frac (25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001) (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001) := rfl
  have hBridge3 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hInt4 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge8 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge10 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge9.trans hBridge8
  have hInt11 : (473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25681489221713485523369314262813050010776759992924143821855664741161869368718344793720114410246599376462123591753001 : Int) * (120760260392491373630601 : Int) * (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 : Int) = (3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601 : Int) * 473454422582699644685847633670878660699788303981873434706996184415416133927702411383099735832139919986329846574465902665001 * 3428116998190187002533001 := rfl
  have hBridge15 : (q11EdgeS001G024082P04LogP5 * (q11EdgeS001G024082P04LogY ^ 2)) = N3.frac (3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601) (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601 : Int) * 1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 = (3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601 : Int) * 1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 := rfl
  have hBridge19 : (q11EdgeS001G024082P04LogP5 * (q11EdgeS001G024082P04LogY ^ 2)) = q11EdgeS001G024082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04LogY ^ 2) 5 q11EdgeS001G024082P04LogP5 q11EdgeS001G024082P04LogP6 q11EdgeS001G024082P04LogP5_exact hBridge19
def q11EdgeS001G024082P04LogPositive : QI := ⟨((1106567290755 : Rat) / 1099511627776), ((138320911549 : Rat) / 137438953472)⟩
theorem q11EdgeS001G024082P04LogPositive_exact : logPos q11EdgeS001G024082P04LogArgument q11EdgeS001G024082P04LogK = q11EdgeS001G024082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G024082P04LogArgument q11EdgeS001G024082P04LogK q11EdgeS001G024082P04LogDown q11EdgeS001G024082P04LogUp q11EdgeS001G024082P04LogY q11EdgeS001G024082P04LogH0 q11EdgeS001G024082P04LogP6 q11EdgeS001G024082P04LogPositive
    q11EdgeS001G024082P04LogDown_exact q11EdgeS001G024082P04LogUp_exact q11EdgeS001G024082P04LogY_exact q11EdgeS001G024082P04LogH0_exact q11EdgeS001G024082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P04LogDown = N3.frac (752005857475) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G024082P04LogUp = N3.frac (188001464369) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G024082P04LogY = N3.frac (-347505770301) (1851517485251) := rfl
  have hBridge7 : q11EdgeS001G024082P04LogH0 = N3.frac (26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716) (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055) := rfl
  have hBridge8 : q11EdgeS001G024082P04LogP6 = N3.frac (3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601) (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752005857475 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752005857474 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G024082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851517485251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851517485250 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347505770301 : Int) * 1 < (0 : Int) * 1851517485251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347505770300 rfl
  have hBridge16 : q11EdgeS001G024082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G024082P04LogY) = N3.frac (347505770301) (1851517485251) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347505770301) (1851517485251))
  have hInt18 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347505770301 : Int) * (26352388215249798428050803678412130768883334462185101077657109280934780222483367709721471017379050403418190658314808395521716 : Int) * (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 : Int) = (-9157606966011375797874773458228731787383546543883053105636778981020177014556222855127389952053153068539743148153369782040995797353356516 : Int) * 1851517485251 * 26039993242048480457721619851898326338488356719003038908884790142847887366023632626070485470767695599248141561595624646575055 := rfl
  have hBridge22 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0) = N3.frac (-9157606966011375797874773458228731787383546543883053105636778981020177014556222855127389952053153068539743148153369782040995797353356516) (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9157606966011375797874773458228731787383546543883053105636778981020177014556222855127389952053153068539743148153369782040995797353356516 : Int) * (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 : Int) = (-18315213932022751595749546916457463574767093087766106211273557962040354029112445710254779904106306137079486296306739564081991594706713032 : Int) * 1 * 48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) = N3.frac (-18315213932022751595749546916457463574767093087766106211273557962040354029112445710254779904106306137079486296306739564081991594706713032) (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3005118700052144108694151011502367774781445082036951577061609641269671225634236634872741595943380169633575961972412366375488634700614328025167361704004447183251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347505770301 : Int) * (3101303325681081138818114596783603676296594123194725244164786878403095327344778949275609767568892432676874850156704840959478438443407183601 : Int) * (3005118700052144108694151011502367774781445082036951577061609641269671225634236634872741595943380169633575961972412366375488634700614328025167361704004447183251 : Int) = (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901 : Int) * 1851517485251 * 1623057153924072590143111066205484360934279001660331362004321806016639617272671929931734315504190259614007483601644997693054862120115251103350198001 := rfl
  have hBridge32 : ((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) = N3.frac (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901) (3005118700052144108694151011502367774781445082036951577061609641269671225634236634872741595943380169633575961972412366375488634700614328025167361704004447183251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851517485251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347505770301 : Int) * (-347505770301 : Int) * (3428116998190187002533001 : Int) = (120760260392491373630601 : Int) * 1851517485251 * 1851517485251 := rfl
  have hBridge37 : (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) = N3.frac (120760260392491373630601) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G024082P04LogY ^ 2) = (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogY) := pow_two q11EdgeS001G024082P04LogY
  have hBridge39 : (q11EdgeS001G024082P04LogY ^ 2) = N3.frac (120760260392491373630601) (3428116998190187002533001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3428116998190187002533001 - (120760260392491373630601 : Int) * 1) * (3428116998190187002533001 : Int) = (3307356737797695628902400 : Int) * 1 * 3428116998190187002533001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2)) = N3.frac (3307356737797695628902400) (3428116998190187002533001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3005118700052144108694151011502367774781445082036951577061609641269671225634236634872741595943380169633575961972412366375488634700614328025167361704004447183251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3428116998190187002533001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2899259151816121799965077905799850369927260869486558524074644533158605432938863456362270315768399729215606392456218381540133229715051939512310561868530214502400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3307356737797695628902400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901 : Int) * 3428116998190187002533001 * (2899259151816121799965077905799850369927260869486558524074644533158605432938863456362270315768399729215606392456218381540133229715051939512310561868530214502400 : Int) = (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901 : Int) * 3005118700052144108694151011502367774781445082036951577061609641269671225634236634872741595943380169633575961972412366375488634700614328025167361704004447183251 * (3307356737797695628902400 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))) = N3.frac (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901) (2899259151816121799965077905799850369927260869486558524074644533158605432938863456362270315768399729215606392456218381540133229715051939512310561868530214502400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2899259151816121799965077905799850369927260869486558524074644533158605432938863456362270315768399729215606392456218381540133229715051939512310561868530214502400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901 : Int) * (1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 : Int) = (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901 : Int) * 1 * 2899259151816121799965077905799850369927260869486558524074644533158605432938863456362270315768399729215606392456218381540133229715051939512310561868530214502400 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2)))) = N3.frac (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901) (1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G024082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G024082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G024082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G024082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188001464369 : Int) * 1099511627776 - (752005857475 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G024082P04LogUp - q11EdgeS001G024082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752005857475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752005857475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752005857475 : Int) = (1 : Int) * 1099511627776 * (752005857475 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G024082P04LogUp - q11EdgeS001G024082P04LogDown) / q11EdgeS001G024082P04LogDown) = N3.frac (1) (752005857475) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-18315213932022751595749546916457463574767093087766106211273557962040354029112445710254779904106306137079486296306739564081991594706713032 : Int) * 1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 - (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901 : Int) * 48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805) * (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) = (-6057494632083096174753094118238177115183704298789731359195161085871965355891371540018322179727178887655188616413926848656010854704777077140122944748923033980591 : Int) * 48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 * 1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) = N3.frac (-6057494632083096174753094118238177115183704298789731359195161085871965355891371540018322179727178887655188616413926848656010854704777077140122944748923033980591) (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G024082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6057494632083096174753094118238177115183704298789731359195161085871965355891371540018322179727178887655188616413926848656010854704777077140122944748923033980591 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200) * (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 : Int) = (306096110203752513170883607978371885335109590205807258819052938307616985748043349062055709546262660851131898518931841653456769931004513130749385377221116377347246065753121101 : Int) * 15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) + ((q11EdgeS001G024082P04LogK : Rat) * L2.lo)) = N3.frac (306096110203752513170883607978371885335109590205807258819052938307616985748043349062055709546262660851131898518931841653456769931004513130749385377221116377347246065753121101) (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-18315213932022751595749546916457463574767093087766106211273557962040354029112445710254779904106306137079486296306739564081991594706713032 : Int) * 1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 + (1077720801127857176607471225687778212538143395723532686993534569558964862511681157778590178230507532902787178233079666317519250678476824732262440033901 : Int) * 48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805) * (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) = (-6057494608373238549940236232873810150052583622950576653277441972014204825594144564761336708598194966584022892552608927528258195719353562213632800639149353234769 : Int) * 48213502803470637088906551013200988240773700845111935844405273566168593479358170459257902480708536628328178550460787064591161483627013805 * 1449629575908060899982538952899925184963630434743279262037322266579302716469431728181135157884199864607803196228109190770066614857525969756155280934265107251200 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) = N3.frac (-6057494608373238549940236232873810150052583622950576653277441972014204825594144564761336708598194966584022892552608927528258195719353562213632800639149353234769) (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752005857475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6057494608373238549940236232873810150052583622950576653277441972014204825594144564761336708598194966584022892552608927528258195719353562213632800639149353234769 : Int) * 752005857475 + (1 : Int) * 15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200) * (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) = (-6057494608352034027160945537030672790077993782692630682705497695440921416233593918897281700015241393045800767934196113803639672463254861087710715390676723855697 : Int) * 15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 * 752005857475 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) + ((q11EdgeS001G024082P04LogUp - q11EdgeS001G024082P04LogDown) / q11EdgeS001G024082P04LogDown)) = N3.frac (-6057494608352034027160945537030672790077993782692630682705497695440921416233593918897281700015241393045800767934196113803639672463254861087710715390676723855697) (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G024082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6057494608352034027160945537030672790077993782692630682705497695440921416233593918897281700015241393045800767934196113803639672463254861087710715390676723855697 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200) * (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 : Int) = (306096110656386602595475443608359252295736695404875309786438483275180540195648457532701330645243850438331544933749329978074973142951775289130917948729750590976576055769177779 : Int) * 15945925334988669899807928481899177034599934782176071882410544932372329881163749009992486736726198510685835158509201098470732763432785667317708090276916179763200 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) + ((q11EdgeS001G024082P04LogUp - q11EdgeS001G024082P04LogDown) / q11EdgeS001G024082P04LogDown)) + ((q11EdgeS001G024082P04LogK : Rat) * L2.hi)) = N3.frac (306096110656386602595475443608359252295736695404875309786438483275180540195648457532701330645243850438331544933749329978074973142951775289130917948729750590976576055769177779) (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106567290755 : Int) * 304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 ≤ (306096110203752513170883607978371885335109590205807258819052938307616985748043349062055709546262660851131898518931841653456769931004513130749385377221116377347246065753121101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14331415400848853914598938643694133460652628545510533580514173452960639127228597448005032743383232044408092938726703184262180635574041419498509616562454547026109112963301376 rfl
  have hInt115 : (306096110203752513170883607978371885335109590205807258819052938307616985748043349062055709546262660851131898518931841653456769931004513130749385377221116377347246065753121101 : Int) * 1099511627776 < ((1106567290755 : Int)+1) * 304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289812973465359602121166298819287606243478207601341423405160587982973997583200575258455667038534311570662920674195986224435572573211695948469250284044009452973890887036698623 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) + ((q11EdgeS001G024082P04LogK : Rat) * L2.lo))) = N3.frac (1106567290755) 1099511627776 := root129_rdn_cert (1106567290755 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106567292392 : Int)-1) * 304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 < (306096110656386602595475443608359252295736695404875309786438483275180540195648457532701330645243850438331544933749329978074973142951775289130917948729750590976576055769177779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110555680424331177329914734400918116676709929641520939275253335682592300277714817865637967753026600835848935950042537843223677490793706781264836490537692565834415517418389503 rfl
  have hInt119 : (306096110656386602595475443608359252295736695404875309786438483275180540195648457532701330645243850438331544933749329978074973142951775289130917948729750590976576055769177779 : Int) * 1099511627776 ≤ (1106567292392 : Int) * 304144388866208456035765237462981739704130836146851956985674761435934636710429172706460699781917543615071013612922689408697753208785737367967759900606464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 193588708441877278705850503062063623027420906505331017710421425753342336432714354840822732028890942779222077662880151565474075717992030586702923410068771434165584482581610496 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) + ((q11EdgeS001G024082P04LogUp - q11EdgeS001G024082P04LogDown) / q11EdgeS001G024082P04LogDown)) + ((q11EdgeS001G024082P04LogK : Rat) * L2.hi))) = N3.frac (1106567292392) 1099511627776 := root129_rup_cert (1106567292392 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G024082P04LogPositive.lo = N3.frac (1106567290755) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G024082P04LogPositive.hi = N3.frac (138320911549) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106567290755 : Int) * 1099511627776 = (1106567290755 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) + ((q11EdgeS001G024082P04LogK : Rat) * L2.lo))) = q11EdgeS001G024082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106567292392 : Int) * 137438953472 = (138320911549 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G024082P04LogY * q11EdgeS001G024082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G024082P04LogY) * q11EdgeS001G024082P04LogP6) / ((1 : Rat) - (q11EdgeS001G024082P04LogY ^ 2))))) + ((q11EdgeS001G024082P04LogUp - q11EdgeS001G024082P04LogDown) / q11EdgeS001G024082P04LogDown)) + ((q11EdgeS001G024082P04LogK : Rat) * L2.hi))) = q11EdgeS001G024082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G024082P04LogValue : QI := ⟨((1106567290755 : Rat) / 1099511627776), ((138320911549 : Rat) / 137438953472)⟩
theorem q11EdgeS001G024082P04LogValue_exact : logI q11EdgeS001G024082P04LogArgument = q11EdgeS001G024082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G024082P04LogArgument q11EdgeS001G024082P04LogK q11EdgeS001G024082P04LogPositive q11EdgeS001G024082P04LogValue q11EdgeS001G024082P04LogK_exact q11EdgeS001G024082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P04LogArgument = N3.frac (4295641591546781203072745947199218351038041) (1570169910151305226732974699985476025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570169910151305226732974699985476025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570169910151305226732974699985476024999999 rfl
  have hInt7 : (0 : Int) * 1570169910151305226732974699985476025000000 < (4295641591546781203072745947199218351038041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4295641591546781203072745947199218351038040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G024082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P04LogPositive.lo = N3.frac (1106567290755) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G024082P04LogPositive.hi = N3.frac (138320911549) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G024082P04LogValue.lo = N3.frac (1106567290755) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G024082P04LogValue.hi = N3.frac (138320911549) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1106567290755 : Int) * 1099511627776 = (1106567290755 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G024082P04LogPositive.lo = q11EdgeS001G024082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138320911549 : Int) * 137438953472 = (138320911549 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G024082P04LogPositive.hi = q11EdgeS001G024082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G024082P04AtanMagnitude : Rat := ((2067741599677995257179 : Rat) / 141726033275000000000)
def q11EdgeS001G024082P04AtanReduced : Rat := ((141726033275000000000 : Rat) / 2067741599677995257179)
def q11EdgeS001G024082P04AtanRatio : Rat := ((141726033275000000000 : Rat) / 2067741599677995257179)
def q11EdgeS001G024082P04AtanDown : Rat := ((37681067491 : Rat) / 549755813888)
def q11EdgeS001G024082P04AtanUp : Rat := ((75362134983 : Rat) / 1099511627776)
def q11EdgeS001G024082P04AtanIndex : Nat := 0
theorem q11EdgeS001G024082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G024082P04AtanArgument = q11EdgeS001G024082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G024082P04AtanArgument = N3.frac (2067741599677995257179) (141726033275000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (0 : Int) * 141726033275000000000 ≤ (2067741599677995257179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2067741599677995257179 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G024082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G024082P04AtanMagnitude = N3.frac (2067741599677995257179) (141726033275000000000) := rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2067741599677995257179 : Int) * 141726033275000000000 = (2067741599677995257179 : Int) * 141726033275000000000 := rfl
  have hBridge11 : q11EdgeS001G024082P04AtanArgument = q11EdgeS001G024082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G024082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G024082P04AtanMagnitude = q11EdgeS001G024082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G024082P04AtanMagnitude = N3.frac (2067741599677995257179) (141726033275000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt5 : (1 : Int) * 141726033275000000000 < (2067741599677995257179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926015566402995257178 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (141726033275000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 141726033275000000000 * (2067741599677995257179 : Int) = (141726033275000000000 : Int) * 1 * (2067741599677995257179 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G024082P04AtanMagnitude) = N3.frac (141726033275000000000) (2067741599677995257179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G024082P04AtanReduced = N3.frac (141726033275000000000) (2067741599677995257179) := rfl
  have hInt14 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (141726033275000000000 : Int) * 2067741599677995257179 = (141726033275000000000 : Int) * 2067741599677995257179 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G024082P04AtanMagnitude) = q11EdgeS001G024082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G024082P04AtanIndex_exact : atIdx q11EdgeS001G024082P04AtanReduced = q11EdgeS001G024082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G024082P04AtanReduced = N3.frac (141726033275000000000) (2067741599677995257179) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2067741599677995257179 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067741599677995257178 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (141726033275000000000 : Int) * 8 < (1 : Int) * 2067741599677995257179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 933933333477995257178 rfl
  have hBridge13 : q11EdgeS001G024082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G024082P04AtanIndex]
theorem q11EdgeS001G024082P04AtanRatio_exact : (q11EdgeS001G024082P04AtanReduced - (q11EdgeS001G024082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G024082P04AtanReduced * ((q11EdgeS001G024082P04AtanIndex : Rat) / 4)) = q11EdgeS001G024082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G024082P04AtanReduced = N3.frac (141726033275000000000) (2067741599677995257179) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G024082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G024082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G024082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((141726033275000000000 : Int) * 1 - (0 : Int) * 2067741599677995257179) * (2067741599677995257179 : Int) = (141726033275000000000 : Int) * 2067741599677995257179 * 1 := rfl
  have hBridge16 : (q11EdgeS001G024082P04AtanReduced - ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (141726033275000000000) (2067741599677995257179) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141726033275000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2067741599677995257179 * 1 := rfl
  have hBridge22 : (q11EdgeS001G024082P04AtanReduced * ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G024082P04AtanReduced * ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (141726033275000000000 : Int) * 1 * (2067741599677995257179 : Int) = (141726033275000000000 : Int) * 2067741599677995257179 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P04AtanReduced - ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P04AtanReduced * ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (141726033275000000000) (2067741599677995257179) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G024082P04AtanRatio = N3.frac (141726033275000000000) (2067741599677995257179) := rfl
  have hInt35 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2067741599677995257179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (141726033275000000000 : Int) * 2067741599677995257179 = (141726033275000000000 : Int) * 2067741599677995257179 := rfl
  have hBridge38 : ((q11EdgeS001G024082P04AtanReduced - ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G024082P04AtanReduced * ((q11EdgeS001G024082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G024082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G024082P04AtanDown_exact : rdn q11EdgeS001G024082P04AtanRatio = q11EdgeS001G024082P04AtanDown := by
  have hBridge1 : q11EdgeS001G024082P04AtanRatio = N3.frac (141726033275000000000) (2067741599677995257179) := rfl
  have hInt2 : 0 < (2067741599677995257179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (75362134982 : Int) * 2067741599677995257179 ≤ (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1601103939720397464222 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 < ((75362134982 : Int)+1) * 2067741599677995257179 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466637659957597792956 rfl
  have hBridge5 : (rdn q11EdgeS001G024082P04AtanRatio) = N3.frac (75362134982) 1099511627776 := root129_rdn_cert (75362134982 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75362134982 : Int) * 549755813888 = (37681067491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G024082P04AtanRatio) = q11EdgeS001G024082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G024082P04AtanUp_exact : rup q11EdgeS001G024082P04AtanRatio = q11EdgeS001G024082P04AtanUp := by
  have hBridge1 : q11EdgeS001G024082P04AtanRatio = N3.frac (141726033275000000000) (2067741599677995257179) := rfl
  have hInt2 : 0 < (2067741599677995257179 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((75362134983 : Int)-1) * 2067741599677995257179 < (141726033275000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1601103939720397464221 rfl
  have hInt4 : (141726033275000000000 : Int) * 1099511627776 ≤ (75362134983 : Int) * 2067741599677995257179 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 466637659957597792957 rfl
  have hBridge5 : (rup q11EdgeS001G024082P04AtanRatio) = N3.frac (75362134983) 1099511627776 := root129_rup_cert (75362134983 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G024082P04AtanUp = N3.frac (75362134983) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75362134983 : Int) * 1099511627776 = (75362134983 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G024082P04AtanRatio) = q11EdgeS001G024082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G024082P04AtanH0 : Rat := ((8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G024082P04AtanH1 : Rat := ((9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G024082P04AtanH2 : Rat := ((19067675160401900958912995748556616451318062041186293557308523893750851517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G024082P04AtanH3 : Rat := ((9010125594161738685009485661325105573114114548079 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G024082P04AtanH4 : Rat := ((3311767238314878557126255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G024082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G024082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G024082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G024082P04AtanP1 : Rat := ((1419862847261297035081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G024082P04AtanP2 : Rat := ((2016010505032957313353811211756121344676561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G024082P04AtanP3 : Rat := ((2862458415784780167425274679593152640093220554245611252215436441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G024082P04AtanP4 : Rat := ((4064298356403239604876806553877741560668039521755917548098830389326232761693702786721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G024082P04AtanP5 : Rat := ((5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G024082P04AtanP6 : Rat := ((8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G024082P04AtanH6_exact : hsum (-q11EdgeS001G024082P04AtanDown ^ 2) 6 0 = q11EdgeS001G024082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge8 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (-1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G024082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G024082P04AtanH5_exact : hsum (-q11EdgeS001G024082P04AtanDown ^ 2) 5 1 = q11EdgeS001G024082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge8 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (-1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1419862847261297035081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH6)) = q11EdgeS001G024082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P04AtanDown ^ 2) 5 0 q11EdgeS001G024082P04AtanH6 q11EdgeS001G024082P04AtanH5 q11EdgeS001G024082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0970b033823e2da4 : q11EdgeS001G024082P04AtanH4 = N3.frac (3311767238314878557126255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanH4_exact : hsum (-q11EdgeS001G024082P04AtanDown ^ 2) 4 2 = q11EdgeS001G024082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge8 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (-1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P04AtanH4 = N3.frac (3311767238314878557126255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0970b033823e2da4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1419862847261297035081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1419862847261297035081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH5) = N3.frac (-1419862847261297035081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1419862847261297035081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311767238314878557126255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH5)) = N3.frac (3311767238314878557126255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311767238314878557126255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311767238314878557126255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH5)) = q11EdgeS001G024082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P04AtanDown ^ 2) 4 1 q11EdgeS001G024082P04AtanH5 q11EdgeS001G024082P04AtanH4 q11EdgeS001G024082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_77841004856776bd : q11EdgeS001G024082P04AtanH3 = N3.frac (9010125594161738685009485661325105573114114548079) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanH3_exact : hsum (-q11EdgeS001G024082P04AtanDown ^ 2) 3 3 = q11EdgeS001G024082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge8 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (-1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P04AtanH3 = N3.frac (9010125594161738685009485661325105573114114548079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77841004856776bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P04AtanH4 = N3.frac (3311767238314878557126255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0970b033823e2da4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1419862847261297035081 : Int) * (3311767238314878557126255 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4702255260460445910830605872413658715281151655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH4) = N3.frac (-4702255260460445910830605872413658715281151655) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4702255260460445910830605872413658715281151655 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9010125594161738685009485661325105573114114548079 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH4)) = N3.frac (9010125594161738685009485661325105573114114548079) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9010125594161738685009485661325105573114114548079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9010125594161738685009485661325105573114114548079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH4)) = q11EdgeS001G024082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P04AtanDown ^ 2) 3 2 q11EdgeS001G024082P04AtanH4 q11EdgeS001G024082P04AtanH3 q11EdgeS001G024082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a47b5dbed131bef : q11EdgeS001G024082P04AtanH2 = N3.frac (19067675160401900958912995748556616451318062041186293557308523893750851517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanH2_exact : hsum (-q11EdgeS001G024082P04AtanDown ^ 2) 2 4 = q11EdgeS001G024082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge8 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (-1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P04AtanH2 = N3.frac (19067675160401900958912995748556616451318062041186293557308523893750851517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4a47b5dbed131bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P04AtanH3 = N3.frac (9010125594161738685009485661325105573114114548079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_77841004856776bd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1419862847261297035081 : Int) * (9010125594161738685009485661325105573114114548079 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12793142580308371971229500335059620575282405934003594720398650924159399 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH3) = N3.frac (-12793142580308371971229500335059620575282405934003594720398650924159399) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12793142580308371971229500335059620575282405934003594720398650924159399 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19067675160401900958912995748556616451318062041186293557308523893750851517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH3)) = N3.frac (19067675160401900958912995748556616451318062041186293557308523893750851517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19067675160401900958912995748556616451318062041186293557308523893750851517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19067675160401900958912995748556616451318062041186293557308523893750851517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH3)) = q11EdgeS001G024082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P04AtanDown ^ 2) 2 3 q11EdgeS001G024082P04AtanH3 q11EdgeS001G024082P04AtanH2 q11EdgeS001G024082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8da81375b28272fe : q11EdgeS001G024082P04AtanH1 = N3.frac (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanH1_exact : hsum (-q11EdgeS001G024082P04AtanDown ^ 2) 1 5 = q11EdgeS001G024082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge8 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (-1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P04AtanH1 = N3.frac (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8da81375b28272fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P04AtanH2 = N3.frac (19067675160401900958912995748556616451318062041186293557308523893750851517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4a47b5dbed131bef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1419862847261297035081 : Int) * (19067675160401900958912995748556616451318062041186293557308523893750851517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-27073483543901751745034883985764670164992902536316119413522627807649019195407631864511171067877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH2) = N3.frac (-27073483543901751745034883985764670164992902536316119413522627807649019195407631864511171067877) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-27073483543901751745034883985764670164992902536316119413522627807649019195407631864511171067877 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH2)) = N3.frac (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH2)) = q11EdgeS001G024082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P04AtanDown ^ 2) 1 4 q11EdgeS001G024082P04AtanH2 q11EdgeS001G024082P04AtanH1 q11EdgeS001G024082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_82f7b06ebff07307 : q11EdgeS001G024082P04AtanH0 = N3.frac (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanH0_exact : hsum (-q11EdgeS001G024082P04AtanDown ^ 2) 0 6 = q11EdgeS001G024082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge8 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (-1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G024082P04AtanH0 = N3.frac (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_82f7b06ebff07307
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G024082P04AtanH1 = N3.frac (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_8da81375b28272fe
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1419862847261297035081 : Int) * (9609899276177391784060629454396394284390177891689988369995981501234006384228966724684399807103003 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-13644738948167508963842935006310092526345122167139612731676133182392772304084485804548711369995761946879564007871448243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH1) = N3.frac (-13644738948167508963842935006310092526345122167139612731676133182392772304084485804548711369995761946879564007871448243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-13644738948167508963842935006310092526345122167139612731676133182392772304084485804548711369995761946879564007871448243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH1)) = N3.frac (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G024082P04AtanDown ^ 2)) * q11EdgeS001G024082P04AtanH1)) = q11EdgeS001G024082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G024082P04AtanDown ^ 2) 0 5 q11EdgeS001G024082P04AtanH1 q11EdgeS001G024082P04AtanH0 q11EdgeS001G024082P04AtanH1_exact hBridge33
theorem q11EdgeS001G024082P04AtanP0_exact : (q11EdgeS001G024082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G024082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G024082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2c779f89c8f28868 : q11EdgeS001G024082P04AtanP1 = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanP1_exact : (q11EdgeS001G024082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G024082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G024082P04AtanP1 = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2c779f89c8f28868
  have hBridge2 : q11EdgeS001G024082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge10 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1419862847261297035081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04AtanP0 * (q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1419862847261297035081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1419862847261297035081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P04AtanP0 * (q11EdgeS001G024082P04AtanDown ^ 2)) = q11EdgeS001G024082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04AtanDown ^ 2) 0 q11EdgeS001G024082P04AtanP0 q11EdgeS001G024082P04AtanP1 q11EdgeS001G024082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_66d49515afc776f7 : q11EdgeS001G024082P04AtanP2 = N3.frac (2016010505032957313353811211756121344676561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanP2_exact : (q11EdgeS001G024082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G024082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G024082P04AtanP2 = N3.frac (2016010505032957313353811211756121344676561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66d49515afc776f7
  have hBridge2 : q11EdgeS001G024082P04AtanP1 = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2c779f89c8f28868
  have hBridge3 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge10 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1419862847261297035081 : Int) * (1419862847261297035081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2016010505032957313353811211756121344676561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04AtanP1 * (q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (2016010505032957313353811211756121344676561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2016010505032957313353811211756121344676561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2016010505032957313353811211756121344676561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P04AtanP1 * (q11EdgeS001G024082P04AtanDown ^ 2)) = q11EdgeS001G024082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04AtanDown ^ 2) 1 q11EdgeS001G024082P04AtanP1 q11EdgeS001G024082P04AtanP2 q11EdgeS001G024082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5d988ffaedfad35a : q11EdgeS001G024082P04AtanP3 = N3.frac (2862458415784780167425274679593152640093220554245611252215436441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanP3_exact : (q11EdgeS001G024082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G024082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G024082P04AtanP3 = N3.frac (2862458415784780167425274679593152640093220554245611252215436441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d988ffaedfad35a
  have hBridge2 : q11EdgeS001G024082P04AtanP2 = N3.frac (2016010505032957313353811211756121344676561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_66d49515afc776f7
  have hBridge3 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge10 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2016010505032957313353811211756121344676561 : Int) * (1419862847261297035081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2862458415784780167425274679593152640093220554245611252215436441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04AtanP2 * (q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (2862458415784780167425274679593152640093220554245611252215436441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2862458415784780167425274679593152640093220554245611252215436441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2862458415784780167425274679593152640093220554245611252215436441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P04AtanP2 * (q11EdgeS001G024082P04AtanDown ^ 2)) = q11EdgeS001G024082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04AtanDown ^ 2) 2 q11EdgeS001G024082P04AtanP2 q11EdgeS001G024082P04AtanP3 q11EdgeS001G024082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ff9bce2061855038 : q11EdgeS001G024082P04AtanP4 = N3.frac (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanP4_exact : (q11EdgeS001G024082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G024082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G024082P04AtanP4 = N3.frac (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff9bce2061855038
  have hBridge2 : q11EdgeS001G024082P04AtanP3 = N3.frac (2862458415784780167425274679593152640093220554245611252215436441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5d988ffaedfad35a
  have hBridge3 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge10 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2862458415784780167425274679593152640093220554245611252215436441 : Int) * (1419862847261297035081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04AtanP3 * (q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P04AtanP3 * (q11EdgeS001G024082P04AtanDown ^ 2)) = q11EdgeS001G024082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04AtanDown ^ 2) 3 q11EdgeS001G024082P04AtanP3 q11EdgeS001G024082P04AtanP4 q11EdgeS001G024082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a402f58f741972bd : q11EdgeS001G024082P04AtanP5 = N3.frac (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanP5_exact : (q11EdgeS001G024082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G024082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G024082P04AtanP5 = N3.frac (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a402f58f741972bd
  have hBridge2 : q11EdgeS001G024082P04AtanP4 = N3.frac (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ff9bce2061855038
  have hBridge3 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge10 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4064298356403239604876806553877741560668039521755917548098830389326232761693702786721 : Int) * (1419862847261297035081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04AtanP4 * (q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P04AtanP4 * (q11EdgeS001G024082P04AtanDown ^ 2)) = q11EdgeS001G024082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04AtanDown ^ 2) 4 q11EdgeS001G024082P04AtanP4 q11EdgeS001G024082P04AtanP5 q11EdgeS001G024082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_945677bab027ad9a : q11EdgeS001G024082P04AtanP6 = N3.frac (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanP6_exact : (q11EdgeS001G024082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G024082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G024082P04AtanP6 = N3.frac (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_945677bab027ad9a
  have hBridge2 : q11EdgeS001G024082P04AtanP5 = N3.frac (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a402f58f741972bd
  have hBridge3 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (37681067491 : Int) * (37681067491 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1419862847261297035081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G024082P04AtanDown ^ 2) = (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanDown) := pow_two q11EdgeS001G024082P04AtanDown
  have hBridge10 : (q11EdgeS001G024082P04AtanDown ^ 2) = N3.frac (1419862847261297035081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5770746236442113575616285577874652523052188770431803941652615204243786849897938910611363824725624597959401 : Int) * (1419862847261297035081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G024082P04AtanP5 * (q11EdgeS001G024082P04AtanDown ^ 2)) = N3.frac (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G024082P04AtanP5 * (q11EdgeS001G024082P04AtanDown ^ 2)) = q11EdgeS001G024082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G024082P04AtanDown ^ 2) 5 q11EdgeS001G024082P04AtanP5 q11EdgeS001G024082P04AtanP6 q11EdgeS001G024082P04AtanP5_exact hBridge19
def q11EdgeS001G024082P04AtanSeries : QI := ⟨((1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Rat) / (45045 * 2 ^ 507)), ((1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082P04AtanShifted : QI := ⟨((1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Rat) / (45045 * 2 ^ 507)), ((1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G024082P04AtanPositive : QI := ⟨((540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G024082P04AtanValue : QI := ⟨((206483046881 : Rat) / 137438953472), ((825932187525 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_14469a82af0d3d6c : q11EdgeS001G024082P04AtanSeries.lo = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da472231172e4871 : q11EdgeS001G024082P04AtanSeries.hi = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanSeries_exact : atser q11EdgeS001G024082P04AtanRatio = q11EdgeS001G024082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G024082P04AtanRatio q11EdgeS001G024082P04AtanDown q11EdgeS001G024082P04AtanUp q11EdgeS001G024082P04AtanH0 q11EdgeS001G024082P04AtanP6 q11EdgeS001G024082P04AtanSeries
    q11EdgeS001G024082P04AtanDown_exact q11EdgeS001G024082P04AtanUp_exact q11EdgeS001G024082P04AtanH0_exact q11EdgeS001G024082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P04AtanDown = N3.frac (37681067491) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G024082P04AtanUp = N3.frac (75362134983) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G024082P04AtanH0 = N3.frac (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_82f7b06ebff07307
  have hBridge7 : q11EdgeS001G024082P04AtanP6 = N3.frac (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_945677bab027ad9a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (37681067491 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37681067491 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G024082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (37681067491 : Int) * (8724144155164272201151156997601537704888137858451277840352537412143138487743136939382678973313283130558398259122568067917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (328735064711958117003471874719360467383271163249614805037516685460068084309208819284933902269804409529362769318854393808421948786247 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanH0) = N3.frac (328735064711958117003471874719360467383271163249614805037516685460068084309208819284933902269804409529362769318854393808421948786247) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (37681067491 : Int) * (8193668182097113413959052691759739259353441314903383494282057438953187150895931953646797775523346791978451360047281124110746481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (308746163768460608467672485988623954588259375209982177592297618947533657422463613062708470555523898314738363115602340988667385508951749171 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanP6) = N3.frac (308746163768460608467672485988623954588259375209982177592297618947533657422463613062708470555523898314738363115602340988667385508951749171) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (308746163768460608467672485988623954588259375209982177592297618947533657422463613062708470555523898314738363115602340988667385508951749171 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (308746163768460608467672485988623954588259375209982177592297618947533657422463613062708470555523898314738363115602340988667385508951749171 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanP6) / (13 : Rat)) = N3.frac (308746163768460608467672485988623954588259375209982177592297618947533657422463613062708470555523898314738363115602340988667385508951749171) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((328735064711958117003471874719360467383271163249614805037516685460068084309208819284933902269804409529362769318854393808421948786247 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (308746163768460608467672485988623954588259375209982177592297618947533657422463613062708470555523898314738363115602340988667385508951749171 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanH0) - ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanP6) / (13 : Rat))) = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((328735064711958117003471874719360467383271163249614805037516685460068084309208819284933902269804409529362769318854393808421948786247 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (308746163768460608467672485988623954588259375209982177592297618947533657422463613062708470555523898314738363115602340988667385508951749171 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1291602999514660483247747239090885925447797775409550537244058054206529197186448175187409887625384977288306720247327991801335785005148439910249829914988852299 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanH0) + ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanP6) / (13 : Rat))) = N3.frac (1291602999514660483247747239090885925447797775409550537244058054206529197186448175187409887625384977288306720247327991801335785005148439910249829914988852299) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((75362134983 : Int) * 549755813888 - (37681067491 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G024082P04AtanUp - q11EdgeS001G024082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1291602999514660483247747239090885925447797775409550537244058054206529197186448175187409887625384977288306720247327991801335785005148439910249829914988852299 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanH0) + ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P04AtanUp - q11EdgeS001G024082P04AtanDown)) = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G024082P04AtanSeries.lo = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14469a82af0d3d6c
  have hBridge52 : q11EdgeS001G024082P04AtanSeries.hi = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da472231172e4871
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanH0) - ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanP6) / (13 : Rat))) = q11EdgeS001G024082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanH0) + ((q11EdgeS001G024082P04AtanDown * q11EdgeS001G024082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G024082P04AtanUp - q11EdgeS001G024082P04AtanDown)) = q11EdgeS001G024082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4311836f034a55a2 : q11EdgeS001G024082P04AtanShifted.lo = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba29ff870ed3e177 : q11EdgeS001G024082P04AtanShifted.hi = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanShifted_exact : atanS q11EdgeS001G024082P04AtanReduced = q11EdgeS001G024082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G024082P04AtanReduced q11EdgeS001G024082P04AtanRatio q11EdgeS001G024082P04AtanIndex q11EdgeS001G024082P04AtanSeries q11EdgeS001G024082P04AtanShifted
    q11EdgeS001G024082P04AtanIndex_exact q11EdgeS001G024082P04AtanRatio_exact q11EdgeS001G024082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P04AtanSeries.lo = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_14469a82af0d3d6c
  have hBridge5 : q11EdgeS001G024082P04AtanSeries.hi = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da472231172e4871
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G024082P04AtanSeries.lo) = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G024082P04AtanSeries.hi) = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G024082P04AtanShifted.lo = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4311836f034a55a2
  have hBridge17 : q11EdgeS001G024082P04AtanShifted.hi = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba29ff870ed3e177
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G024082P04AtanSeries.lo) = q11EdgeS001G024082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G024082P04AtanSeries.hi) = q11EdgeS001G024082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G024082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_43a7dadf534931f0 : q11EdgeS001G024082P04AtanPositive.lo = N3.frac (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20d10c825ce114ef : q11EdgeS001G024082P04AtanPositive.hi = N3.frac (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G024082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G024082P04AtanPositive_exact : atanP q11EdgeS001G024082P04AtanMagnitude = q11EdgeS001G024082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G024082P04AtanMagnitude q11EdgeS001G024082P04AtanReduced q11EdgeS001G024082P04AtanShifted q11EdgeS001G024082P04AtanPositive
    q11EdgeS001G024082P04AtanReduced_exact q11EdgeS001G024082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P04AtanMagnitude = N3.frac (2067741599677995257179) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (1 : Int) * 141726033275000000000 < (2067741599677995257179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1926015566402995257178 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G024082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G024082P04AtanShifted.lo = N3.frac (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4311836f034a55a2
  have hBridge24 : q11EdgeS001G024082P04AtanShifted.hi = N3.frac (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ba29ff870ed3e177
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1291602999531825908473453277916884954648973700243833447807576563177531482983118691541796648167171987592566363294312171990833314464172543189604510189845034059 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P04AtanShifted.hi) = N3.frac (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1291602999514658343636832323658869244477469874245545240606587849030038482563948868779163949952546452718605770466712670664479393880925388445268252879367097269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P04AtanShifted.lo) = N3.frac (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G024082P04AtanPositive.lo = N3.frac (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43a7dadf534931f0
  have hBridge46 : q11EdgeS001G024082P04AtanPositive.hi = N3.frac (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20d10c825ce114ef
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G024082P04AtanShifted.hi) = q11EdgeS001G024082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G024082P04AtanShifted.lo) = q11EdgeS001G024082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G024082P04AtanValue_exact : atanI q11EdgeS001G024082P04AtanArgument = q11EdgeS001G024082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G024082P04AtanArgument q11EdgeS001G024082P04AtanMagnitude q11EdgeS001G024082P04AtanPositive q11EdgeS001G024082P04AtanValue
    q11EdgeS001G024082P04AtanMagnitude_exact q11EdgeS001G024082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P04AtanArgument = N3.frac (2067741599677995257179) (141726033275000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (141726033275000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141726033274999999999 rfl
  have hInt7 : (0 : Int) * 141726033275000000000 ≤ (2067741599677995257179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2067741599677995257179 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G024082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G024082P04AtanPositive.lo = N3.frac (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43a7dadf534931f0
  have hBridge10 : q11EdgeS001G024082P04AtanPositive.hi = N3.frac (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20d10c825ce114ef
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1651864375048 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 74029298319340708207595663068491223789537159771585160503134571027495453259062040718050133043810960481579452511083693174072194573612181217825153921281105742201263275114496 rfl
  have hInt13 : (540827835329010203588332110705391408352293020278721476484084793376224870192972172237343196199201275297362899284037395264706803919301691797857061728339807404416288323538721 : Int) * 1099511627776 < ((1651864375048 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 285955760110057999152619497804553707391123584769454520752419285603096213877286995719246989292176228871110222016567535826440967831440083259926758982194094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G024082P04AtanPositive.lo) = N3.frac (1651864375048) 1099511627776 := root129_rdn_cert (1651864375048 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1651864375050 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 74074171191473863332175341884044427174074206130395281573726352411043189307401760798080175782094296511758682784385035781965636434308447328369813779466047210190240871350271 rfl
  have hInt17 : (540827835329337648903330525267901555540741736807236180189689572512204700107489112029121808721410759715884387658084570235181531599939504574793531373954201737478570837274847 : Int) * 1099511627776 ≤ (1651864375050 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 285910887237924844028039818989000504006586538410644399681827504219548477828947275639216946553892892840930991743266193218547525970743817149382099124009152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G024082P04AtanPositive.hi) = N3.frac (1651864375050) 1099511627776 := root129_rup_cert (1651864375050 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G024082P04AtanValue.lo = N3.frac (206483046881) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G024082P04AtanValue.hi = N3.frac (825932187525) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1651864375048 : Int) * 137438953472 = (206483046881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G024082P04AtanPositive.lo) = q11EdgeS001G024082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1651864375050 : Int) * 549755813888 = (825932187525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G024082P04AtanPositive.hi) = q11EdgeS001G024082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G024082P04 : EV := ⟨⟨((-357262672891 : Rat) / 549755813888), ((-357262672215 : Rat) / 549755813888)⟩, ⟨((1106567290755 : Rat) / 2199023255552), ((138320911549 : Rat) / 274877906944)⟩, ⟨((206483046881 : Rat) / 137438953472), ((825932187525 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G024082P04AtU_exact : edge q11EdgeS001G024082P04U q11EdgeS001G024082Y = q11EdgeS001G024082P04 := by
  refine q11Edge082_exact q11EdgeS001G024082P04U q11EdgeS001G024082Y q11EdgeS001G024082P04LogArgument q11EdgeS001G024082P04AtanArgument q11EdgeS001G024082P04LogValue q11EdgeS001G024082P04AtanValue q11EdgeS001G024082P04
    q11EdgeS001G024082P04LogArgument_exact q11EdgeS001G024082P04AtanArgument_exact q11EdgeS001G024082P04LogValue_exact q11EdgeS001G024082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G024082P04U = N3.frac (2067741599677995257179) (1253064208311491605000) := rfl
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
  have hInt18 : (0 : Int) * 1253064208311491605000 ≤ (2067741599677995257179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2067741599677995257179 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G024082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250612841662298321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250612841662298320 rfl
  have hInt22 : (0 : Int) * 250612841662298321 ≤ (28345206655000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345206655000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G024082P04LogValue.lo = N3.frac (1106567290755) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G024082P04LogValue.hi = N3.frac (138320911549) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1106567290755 : Int) * (2199023255552 : Int) = (1106567290755 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.lo) = N3.frac (1106567290755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138320911549 : Int) * (274877906944 : Int) = (138320911549 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.hi) = N3.frac (138320911549) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G024082P04AtanValue.lo = N3.frac (206483046881) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G024082P04AtanValue.hi = N3.frac (825932187525) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1106567290755 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092455964797 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1092455964797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2067741599677995257179 : Int) * (-1092455964797 : Int) * (2755517334776825766120217640960000 : Int) = (-2258916644227116453212274585527663 : Int) * 1253064208311491605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2258916644227116453212274585527663) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538186979448598782445355008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28345206655000000 : Int) * (206483046881 : Int) * (538186979448598782445355008 : Int) = (91450072415562471766484375 : Int) * 250612841662298321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.lo) = N3.frac (91450072415562471766484375) (538186979448598782445355008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538186979448598782445355008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755517334776825766120217640960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2258916644227116453212274585527663 : Int) * 538186979448598782445355008 + (91450072415562471766484375 : Int) * 2755517334776825766120217640960000) * (2755517334776825766120217640960000 : Int) = (-1790692273459436597767874585527663 : Int) * 2755517334776825766120217640960000 * 538186979448598782445355008 := rfl
  have hBridge57 : ((q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.lo)) = N3.frac (-1790692273459436597767874585527663) (2755517334776825766120217640960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138320911549 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136556995395 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136556995395) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253064208311491605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68887933369420644153005441024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2067741599677995257179 : Int) * (-136556995395 : Int) * (68887933369420644153005441024000 : Int) = (-56472916021055586363484908738141 : Int) * 1253064208311491605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.hi) - (1 : Rat))) = N3.frac (-56472916021055586363484908738141) (68887933369420644153005441024000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250612841662298321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28345206655000000 : Int) * (825932187525 : Int) * (2152747917794395129781420032 : Int) = (365800289662692780919921875 : Int) * 250612841662298321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.hi) = N3.frac (365800289662692780919921875) (2152747917794395129781420032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68887933369420644153005441024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152747917794395129781420032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68887933369420644153005441024000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-56472916021055586363484908738141 : Int) * 2152747917794395129781420032 + (365800289662692780919921875 : Int) * 68887933369420644153005441024000) * (68887933369420644153005441024000 : Int) = (-44767306751849417374047408738141 : Int) * 68887933369420644153005441024000 * 2152747917794395129781420032 := rfl
  have hBridge77 : ((q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.hi)) = N3.frac (-44767306751849417374047408738141) (68887933369420644153005441024000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755517334776825766120217640960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-714525345782 : Int) * 2755517334776825766120217640960000 ≤ (-1790692273459436597767874585527663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2415228017792416754698249423552512 rfl
  have hInt80 : (-1790692273459436597767874585527663 : Int) * 1099511627776 < ((-714525345782 : Int)+1) * 2755517334776825766120217640960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 340289316984409011421968217407487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.lo))) = N3.frac (-714525345782) 1099511627776 := root129_rdn_cert (-714525345782 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68887933369420644153005441024000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-714525344430 : Int)-1) * 68887933369420644153005441024000 < (-44767306751849417374047408738141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51595930972017172422440291139583 rfl
  have hInt84 : (-44767306751849417374047408738141 : Int) * 1099511627776 ≤ (-714525344430 : Int) * 68887933369420644153005441024000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17292002397403471730565149884416 rfl
  have hBridge85 : (rup ((q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.hi))) = N3.frac (-714525344430) 1099511627776 := root129_rup_cert (-714525344430 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G024082P04.g.lo = N3.frac (-357262672891) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-714525345782 : Int) * 549755813888 = (-357262672891 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.lo))) = q11EdgeS001G024082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G024082P04.g.hi = N3.frac (-357262672215) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-714525344430 : Int) * 549755813888 = (-357262672215 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G024082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G024082Y * q11EdgeS001G024082P04AtanValue.hi))) = q11EdgeS001G024082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G024082P04.l.lo = N3.frac (1106567290755) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1106567290755 : Int) * 2199023255552 = (1106567290755 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.lo) = q11EdgeS001G024082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G024082P04.l.hi = N3.frac (138320911549) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138320911549 : Int) * 274877906944 = (138320911549 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G024082P04LogValue.hi) = q11EdgeS001G024082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G024082P04.a.lo = N3.frac (206483046881) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206483046881 : Int) * 137438953472 = (206483046881 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G024082P04AtanValue.lo = q11EdgeS001G024082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G024082P04.a.hi = N3.frac (825932187525) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (825932187525 : Int) * 549755813888 = (825932187525 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G024082P04AtanValue.hi = q11EdgeS001G024082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G024082P04_exact : edge (q11EdgeS001G024082X - pinnedEdge 4) q11EdgeS001G024082Y = q11EdgeS001G024082P04 := by
  rw [q11EdgeS001G024082P04U_exact]
  exact q11EdgeS001G024082P04AtU_exact

end Li2Lean.P0.Q11Data
end
