/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G003.Coordinates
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
def q11EdgeS002G003082P04U : Rat := ((2065872030478023074099 : Rat) / 1255141045903107005000)
def q11EdgeS002G003082P04LogArgument : Rat := ((4301527444836994203330614161311058044661801 : Rat) / 1575379045110745365820642712480070025000000)
def q11EdgeS002G003082P04AtanArgument : Rat := ((2065872030478023074099 : Rat) / 183576138225000000000)
theorem q11EdgeS002G003082P04U_exact : q11EdgeS002G003082X - pinnedEdge 4 = q11EdgeS002G003082P04U := by
  have hBridge1 : q11EdgeS002G003082X = N3.frac (3007227814905353327849) (1255141045903107005000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007227814905353327849 : Int) * 32 - (24 : Int) * 1255141045903107005000) * (1255141045903107005000 : Int) = (2065872030478023074099 : Int) * 1255141045903107005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G003082X - pinnedEdge 4) = N3.frac (2065872030478023074099) (1255141045903107005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G003082P04U = N3.frac (2065872030478023074099) (1255141045903107005000) := rfl
  have hInt9 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2065872030478023074099 : Int) * 1255141045903107005000 = (2065872030478023074099 : Int) * 1255141045903107005000 := rfl
  have hBridge12 : (q11EdgeS002G003082X - pinnedEdge 4) = q11EdgeS002G003082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G003082P04LogArgument_exact : q11EdgeS002G003082P04U ^ 2 + q11EdgeS002G003082Y ^ 2 = q11EdgeS002G003082P04LogArgument := by
  have hBridge1 : q11EdgeS002G003082P04U = N3.frac (2065872030478023074099) (1255141045903107005000) := rfl
  have hInt2 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2065872030478023074099 : Int) * (2065872030478023074099 : Int) * (1575379045110745365820642712480070025000000 : Int) = (4267827246311389897179989161311058044661801 : Int) * 1255141045903107005000 * 1255141045903107005000 := rfl
  have hBridge6 : (q11EdgeS002G003082P04U * q11EdgeS002G003082P04U) = N3.frac (4267827246311389897179989161311058044661801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04U ^ 2) = (q11EdgeS002G003082P04U * q11EdgeS002G003082P04U) := pow_two q11EdgeS002G003082P04U
  have hBridge8 : (q11EdgeS002G003082P04U ^ 2) = N3.frac (4267827246311389897179989161311058044661801) (1575379045110745365820642712480070025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt10 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (36715227645000000 : Int) * (36715227645000000 : Int) * (63015161804429814632825708499202801 : Int) = (1348007941024172246025000000000000 : Int) * 251028209180621401 * 251028209180621401 := rfl
  have hBridge14 : (q11EdgeS002G003082Y * q11EdgeS002G003082Y) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G003082Y ^ 2) = (q11EdgeS002G003082Y * q11EdgeS002G003082Y) := pow_two q11EdgeS002G003082Y
  have hBridge16 : (q11EdgeS002G003082Y ^ 2) = N3.frac (1348007941024172246025000000000000) (63015161804429814632825708499202801) := hBridge15.trans hBridge14
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63015161804429814632825708499202801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4267827246311389897179989161311058044661801 : Int) * 63015161804429814632825708499202801 + (1348007941024172246025000000000000 : Int) * 1575379045110745365820642712480070025000000) * (1575379045110745365820642712480070025000000 : Int) = (4301527444836994203330614161311058044661801 : Int) * 1575379045110745365820642712480070025000000 * 63015161804429814632825708499202801 := rfl
  have hBridge21 : ((q11EdgeS002G003082P04U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = N3.frac (4301527444836994203330614161311058044661801) (1575379045110745365820642712480070025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G003082P04LogArgument = N3.frac (4301527444836994203330614161311058044661801) (1575379045110745365820642712480070025000000) := rfl
  have hInt23 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4301527444836994203330614161311058044661801 : Int) * 1575379045110745365820642712480070025000000 = (4301527444836994203330614161311058044661801 : Int) * 1575379045110745365820642712480070025000000 := rfl
  have hBridge26 : ((q11EdgeS002G003082P04U ^ 2) + (q11EdgeS002G003082Y ^ 2)) = q11EdgeS002G003082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G003082P04AtanArgument_exact : q11EdgeS002G003082P04U / q11EdgeS002G003082Y = q11EdgeS002G003082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G003082P04U = N3.frac (2065872030478023074099) (1255141045903107005000) := rfl
  have hBridge2 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
  have hInt3 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (36715227645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2065872030478023074099 : Int) * 251028209180621401 * (183576138225000000000 : Int) = (2065872030478023074099 : Int) * 1255141045903107005000 * (36715227645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G003082P04U / q11EdgeS002G003082Y) = N3.frac (2065872030478023074099) (183576138225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G003082P04AtanArgument = N3.frac (2065872030478023074099) (183576138225000000000) := rfl
  have hInt10 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2065872030478023074099 : Int) * 183576138225000000000 = (2065872030478023074099 : Int) * 183576138225000000000 := rfl
  have hBridge13 : (q11EdgeS002G003082P04U / q11EdgeS002G003082Y) = q11EdgeS002G003082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G003082P04LogK : Int := 2
def q11EdgeS002G003082P04LogDown : Rat := ((750546266543 : Rat) / 1099511627776)
def q11EdgeS002G003082P04LogUp : Rat := ((46909141659 : Rat) / 68719476736)
def q11EdgeS002G003082P04LogY : Rat := ((-348965361233 : Rat) / 1850057894319)
theorem q11EdgeS002G003082P04LogK_exact : logRed q11EdgeS002G003082P04LogArgument = q11EdgeS002G003082P04LogK := by
  have hBridge1 : q11EdgeS002G003082P04LogArgument = N3.frac (4301527444836994203330614161311058044661801) (1575379045110745365820642712480070025000000) := rfl
  have hInt2 : (1575379045110745365820642712480070025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-774464957881237941485201183701912772421799 : Int) * 4301527444836994203330614161311058044661801 + (2114654426647196897530561048100590145564507 : Int) * 1575379045110745365820642712480070025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G003082P04LogArgument.num = (4301527444836994203330614161311058044661801 : Int) ∧ q11EdgeS002G003082P04LogArgument.den = (1575379045110745365820642712480070025000000 : Nat) := N3.canonical hInt2 (-774464957881237941485201183701912772421799) (2114654426647196897530561048100590145564507) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4301527444836994203330614161311058044661801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4301527444836994203330614161311058044661801 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4301527444836994203330614161311058044661801 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1575379045110745365820642712480070025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1575379045110745365820642712480070025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1575379045110745365820642712480070025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3150758090221490731641285424960140050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4301527444836994203330614161311058044661801 : Int) * 1 * (3150758090221490731641285424960140050000000 : Int) = (4301527444836994203330614161311058044661801 : Int) * 1575379045110745365820642712480070025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G003082P04LogArgument / pow2z (1 : Int)) = N3.frac (4301527444836994203330614161311058044661801) (3150758090221490731641285424960140050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3150758090221490731641285424960140050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3150758090221490731641285424960140049999999 rfl
  have hInt41 : (4 : Int) * 3150758090221490731641285424960140050000000 < (4301527444836994203330614161311058044661801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301549973625019683426700784092613933985402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G003082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G003082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G003082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4301527444836994203330614161311058044661801 : Int) - (Nat.log2 1575379045110745365820642712480070025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G003082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G003082P04LogDown_exact : rdn (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK) = q11EdgeS002G003082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogArgument = N3.frac (4301527444836994203330614161311058044661801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4301527444836994203330614161311058044661801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (4301527444836994203330614161311058044661801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK) = N3.frac (4301527444836994203330614161311058044661801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6301516180442981463282570849920280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750546266543 : Int) * 6301516180442981463282570849920280100000000 ≤ (4301527444836994203330614161311058044661801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4076294332631308346369874719097830617784576 rfl
  have hInt18 : (4301527444836994203330614161311058044661801 : Int) * 1099511627776 < ((750546266543 : Int)+1) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225221847811673116912696130822449482215423 rfl
  have hBridge19 : (rdn (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK)) = N3.frac (750546266543) 1099511627776 := root129_rdn_cert (750546266543 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P04LogDown = N3.frac (750546266543) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750546266543 : Int) * 1099511627776 = (750546266543 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK)) = q11EdgeS002G003082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P04LogUp_exact : rup (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK) = q11EdgeS002G003082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G003082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G003082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G003082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogArgument = N3.frac (4301527444836994203330614161311058044661801) (1575379045110745365820642712480070025000000) := rfl
  have hInt10 : (1575379045110745365820642712480070025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6301516180442981463282570849920280100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4301527444836994203330614161311058044661801 : Int) * 1 * (6301516180442981463282570849920280100000000 : Int) = (4301527444836994203330614161311058044661801 : Int) * 1575379045110745365820642712480070025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK) = N3.frac (4301527444836994203330614161311058044661801) (6301516180442981463282570849920280100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6301516180442981463282570849920280100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750546266544 : Int)-1) * 6301516180442981463282570849920280100000000 < (4301527444836994203330614161311058044661801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4076294332631308346369874719097830617784575 rfl
  have hInt18 : (4301527444836994203330614161311058044661801 : Int) * 1099511627776 ≤ (750546266544 : Int) * 6301516180442981463282570849920280100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2225221847811673116912696130822449482215424 rfl
  have hBridge19 : (rup (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK)) = N3.frac (750546266544) 1099511627776 := root129_rup_cert (750546266544 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G003082P04LogUp = N3.frac (46909141659) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750546266544 : Int) * 68719476736 = (46909141659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G003082P04LogArgument / pow2z q11EdgeS002G003082P04LogK)) = q11EdgeS002G003082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G003082P04LogY_exact : logCoordinate q11EdgeS002G003082P04LogDown = q11EdgeS002G003082P04LogY := by
  have hBridge1 : q11EdgeS002G003082P04LogDown = N3.frac (750546266543) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750546266543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348965361233 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G003082P04LogDown - (1 : Rat)) = N3.frac (-348965361233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750546266543 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850057894319 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G003082P04LogDown + (1 : Rat)) = N3.frac (1850057894319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348965361233 : Int) * 1099511627776 * (1850057894319 : Int) = (-348965361233 : Int) * 1099511627776 * (1850057894319 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G003082P04LogDown - (1 : Rat)) / (q11EdgeS002G003082P04LogDown + (1 : Rat))) = N3.frac (-348965361233) (1850057894319) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G003082P04LogDown = ((q11EdgeS002G003082P04LogDown - (1 : Rat)) / (q11EdgeS002G003082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G003082P04LogDown = N3.frac (-348965361233) (1850057894319) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt23 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348965361233 : Int) * 1850057894319 = (-348965361233 : Int) * 1850057894319 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G003082P04LogDown = q11EdgeS002G003082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G003082P04LogH0 : Rat := ((61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164 : Rat) / 60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795)
def q11EdgeS002G003082P04LogH1 : Rat := ((5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721 : Rat) / 17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595)
def q11EdgeS002G003082P04LogH2 : Rat := ((1056055802740557224424252773476934347968477776765624809097375763119801526304 : Rat) / 5145782070178721012937865037956618657818254400402944943173904531739405960395)
def q11EdgeS002G003082P04LogH3 : Rat := ((44178174412719733864021788659805565602077882628605 : Rat) / 300684296202028721644536043113231680273450659451439)
def q11EdgeS002G003082P04LogH4 : Rat := ((1435031397989513981879036 : Rat) / 12549952111884191299070457)
def q11EdgeS002G003082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P04LogP1 : Rat := ((121776823340478179280289 : Rat) / 3422714212332052172473761)
def q11EdgeS002G003082P04LogP2 : Rat := ((14829594702898031063081432449714617706023923521 : Rat) / 11714972579299820323813092588827208322342233485121)
def q11EdgeS002G003082P04LogP3 : Rat := ((1805900934345704519724709342739339878729515094508597076069087758777569 : Rat) / 40097003144249774126788558737324301229752631691451519037718736610956410081)
def q11EdgeS002G003082P04LogP4 : Rat := ((219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441 : Rat) / 137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641)
def q11EdgeS002G003082P04LogP5 : Rat := ((26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449 : Rat) / 469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801)
def q11EdgeS002G003082P04LogP6 : Rat := ((3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761 : Rat) / 1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561)
theorem q11EdgeS002G003082P04LogH6_exact : hsum (q11EdgeS002G003082P04LogY ^ 2) 6 0 = q11EdgeS002G003082P04LogH6 := by
  have hBridge1 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt2 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge6 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge8 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G003082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G003082P04LogH5_exact : hsum (q11EdgeS002G003082P04LogY ^ 2) 5 1 = q11EdgeS002G003082P04LogH5 := by
  have hBridge1 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt2 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge6 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge8 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121776823340478179280289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3422714212332052172473761 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH6)) = q11EdgeS002G003082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 5 0 q11EdgeS002G003082P04LogH6 q11EdgeS002G003082P04LogH5 q11EdgeS002G003082P04LogH6_exact hBridge32
theorem q11EdgeS002G003082P04LogH4_exact : hsum (q11EdgeS002G003082P04LogY ^ 2) 4 2 = q11EdgeS002G003082P04LogH4 := by
  have hBridge1 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt2 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge6 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge8 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogH4 = N3.frac (1435031397989513981879036) (12549952111884191299070457) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37649856335652573897211371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121776823340478179280289 : Int) * (1 : Int) * (37649856335652573897211371 : Int) = (121776823340478179280289 : Int) * 3422714212332052172473761 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH5) = N3.frac (121776823340478179280289) (37649856335652573897211371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37649856335652573897211371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12549952111884191299070457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37649856335652573897211371 + (121776823340478179280289 : Int) * 9) * (12549952111884191299070457 : Int) = (1435031397989513981879036 : Int) * 9 * 37649856335652573897211371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH5)) = N3.frac (1435031397989513981879036) (12549952111884191299070457) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12549952111884191299070457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12549952111884191299070457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1435031397989513981879036 : Int) * 12549952111884191299070457 = (1435031397989513981879036 : Int) * 12549952111884191299070457 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH5)) = q11EdgeS002G003082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 4 1 q11EdgeS002G003082P04LogH5 q11EdgeS002G003082P04LogH4 q11EdgeS002G003082P04LogH5_exact hBridge32
theorem q11EdgeS002G003082P04LogH3_exact : hsum (q11EdgeS002G003082P04LogY ^ 2) 3 3 = q11EdgeS002G003082P04LogH3 := by
  have hBridge1 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt2 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge6 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge8 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogH3 = N3.frac (44178174412719733864021788659805565602077882628605) (300684296202028721644536043113231680273450659451439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P04LogH4 = N3.frac (1435031397989513981879036) (12549952111884191299070457) := rfl
  have hInt19 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12549952111884191299070457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42954899457432674520648006159033097181921522778777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121776823340478179280289 : Int) * (1435031397989513981879036 : Int) * (42954899457432674520648006159033097181921522778777 : Int) = (174753565041008477624826071538924060022337121404 : Int) * 3422714212332052172473761 * 12549952111884191299070457 := rfl
  have hBridge23 : ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH4) = N3.frac (174753565041008477624826071538924060022337121404) (42954899457432674520648006159033097181921522778777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42954899457432674520648006159033097181921522778777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (300684296202028721644536043113231680273450659451439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42954899457432674520648006159033097181921522778777 + (174753565041008477624826071538924060022337121404 : Int) * 7) * (300684296202028721644536043113231680273450659451439 : Int) = (44178174412719733864021788659805565602077882628605 : Int) * 7 * 42954899457432674520648006159033097181921522778777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH4)) = N3.frac (44178174412719733864021788659805565602077882628605) (300684296202028721644536043113231680273450659451439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (300684296202028721644536043113231680273450659451439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (300684296202028721644536043113231680273450659451439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44178174412719733864021788659805565602077882628605 : Int) * 300684296202028721644536043113231680273450659451439 = (44178174412719733864021788659805565602077882628605 : Int) * 300684296202028721644536043113231680273450659451439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH4)) = q11EdgeS002G003082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 3 2 q11EdgeS002G003082P04LogH4 q11EdgeS002G003082P04LogH3 q11EdgeS002G003082P04LogH4_exact hBridge32
theorem q11EdgeS002G003082P04LogH2_exact : hsum (q11EdgeS002G003082P04LogY ^ 2) 2 4 = q11EdgeS002G003082P04LogH2 := by
  have hBridge1 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt2 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge6 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge8 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogH2 = N3.frac (1056055802740557224424252773476934347968477776765624809097375763119801526304) (5145782070178721012937865037956618657818254400402944943173904531739405960395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P04LogH3 = N3.frac (44178174412719733864021788659805565602077882628605) (300684296202028721644536043113231680273450659451439) := rfl
  have hInt19 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (300684296202028721644536043113231680273450659451439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1029156414035744202587573007591323731563650880080588988634780906347881192079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121776823340478179280289 : Int) * (44178174412719733864021788659805565602077882628605 : Int) * (1029156414035744202587573007591323731563650880080588988634780906347881192079 : Int) = (5379877740962604367335953177122123280965379337007164092518971354384066845 : Int) * 3422714212332052172473761 * 300684296202028721644536043113231680273450659451439 := rfl
  have hBridge23 : ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH3) = N3.frac (5379877740962604367335953177122123280965379337007164092518971354384066845) (1029156414035744202587573007591323731563650880080588988634780906347881192079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1029156414035744202587573007591323731563650880080588988634780906347881192079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5145782070178721012937865037956618657818254400402944943173904531739405960395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1029156414035744202587573007591323731563650880080588988634780906347881192079 + (5379877740962604367335953177122123280965379337007164092518971354384066845 : Int) * 5) * (5145782070178721012937865037956618657818254400402944943173904531739405960395 : Int) = (1056055802740557224424252773476934347968477776765624809097375763119801526304 : Int) * 5 * 1029156414035744202587573007591323731563650880080588988634780906347881192079 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH3)) = N3.frac (1056055802740557224424252773476934347968477776765624809097375763119801526304) (5145782070178721012937865037956618657818254400402944943173904531739405960395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5145782070178721012937865037956618657818254400402944943173904531739405960395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5145782070178721012937865037956618657818254400402944943173904531739405960395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1056055802740557224424252773476934347968477776765624809097375763119801526304 : Int) * 5145782070178721012937865037956618657818254400402944943173904531739405960395 = (1056055802740557224424252773476934347968477776765624809097375763119801526304 : Int) * 5145782070178721012937865037956618657818254400402944943173904531739405960395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH3)) = q11EdgeS002G003082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 2 3 q11EdgeS002G003082P04LogH3 q11EdgeS002G003082P04LogH2 q11EdgeS002G003082P04LogH3_exact hBridge32
theorem q11EdgeS002G003082P04LogH1_exact : hsum (q11EdgeS002G003082P04LogY ^ 2) 1 5 = q11EdgeS002G003082P04LogH1 := by
  have hBridge1 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt2 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge6 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge8 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogH1 = N3.frac (5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721) (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P04LogH2 = N3.frac (1056055802740557224424252773476934347968477776765624809097375763119801526304) (5145782070178721012937865037956618657818254400402944943173904531739405960395) := rfl
  have hInt19 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5145782070178721012937865037956618657818254400402944943173904531739405960395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121776823340478179280289 : Int) * (1056055802740557224424252773476934347968477776765624809097375763119801526304 : Int) * (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) = (128603120928023708975572465014571680300953218724557119154725030440487343886711789978492570422221856 : Int) * 3422714212332052172473761 * 5145782070178721012937865037956618657818254400402944943173904531739405960395 := rfl
  have hBridge23 : ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH2) = N3.frac (128603120928023708975572465014571680300953218724557119154725030440487343886711789978492570422221856) (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 + (128603120928023708975572465014571680300953218724557119154725030440487343886711789978492570422221856 : Int) * 3) * (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) = (5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721 : Int) * 3 * 17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH2)) = N3.frac (5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721) (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721 : Int) * 17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 = (5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721 : Int) * 17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH2)) = q11EdgeS002G003082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 1 4 q11EdgeS002G003082P04LogH2 q11EdgeS002G003082P04LogH1 q11EdgeS002G003082P04LogH2_exact hBridge32
theorem q11EdgeS002G003082P04LogH0_exact : hsum (q11EdgeS002G003082P04LogY ^ 2) 0 6 = q11EdgeS002G003082P04LogH0 := by
  have hBridge1 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt2 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge6 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge8 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G003082P04LogH0 = N3.frac (61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164) (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G003082P04LogH1 = N3.frac (5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721) (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595) := rfl
  have hInt19 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121776823340478179280289 : Int) * (5999450262649409677790518511091250797729525816938670435989340028734581021816445291891925382136453721 : Int) * (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) = (730593994774642575496305640990215660544084284681772751068383616996735541301274344749915877650034139962703148877498536005369 : Int) * 3422714212332052172473761 * 17612541425164157906444838138230037352285717794642339950503844994882281033789200505740298435142695595 := rfl
  have hBridge23 : ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH1) = N3.frac (730593994774642575496305640990215660544084284681772751068383616996735541301274344749915877650034139962703148877498536005369) (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 + (730593994774642575496305640990215660544084284681772751068383616996735541301274344749915877650034139962703148877498536005369 : Int) * 1) * (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) = (61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164 : Int) * 1 * 60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH1)) = N3.frac (61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164) (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164 : Int) * 60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 = (61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164 : Int) * 60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G003082P04LogY ^ 2) * q11EdgeS002G003082P04LogH1)) = q11EdgeS002G003082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 0 5 q11EdgeS002G003082P04LogH1 q11EdgeS002G003082P04LogH0 q11EdgeS002G003082P04LogH1_exact hBridge32
theorem q11EdgeS002G003082P04LogP0_exact : (q11EdgeS002G003082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P04LogP0 := by
  have hBridge1 : q11EdgeS002G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G003082P04LogP1_exact : (q11EdgeS002G003082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P04LogP1 := by
  have hBridge1 : q11EdgeS002G003082P04LogP1 = N3.frac (121776823340478179280289) (3422714212332052172473761) := rfl
  have hBridge2 : q11EdgeS002G003082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt4 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge8 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge10 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121776823340478179280289 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1 * 3422714212332052172473761 := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogP0 * (q11EdgeS002G003082P04LogY ^ 2)) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121776823340478179280289 : Int) * 3422714212332052172473761 = (121776823340478179280289 : Int) * 3422714212332052172473761 := rfl
  have hBridge19 : (q11EdgeS002G003082P04LogP0 * (q11EdgeS002G003082P04LogY ^ 2)) = q11EdgeS002G003082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 0 q11EdgeS002G003082P04LogP0 q11EdgeS002G003082P04LogP1 q11EdgeS002G003082P04LogP0_exact hBridge19
theorem q11EdgeS002G003082P04LogP2_exact : (q11EdgeS002G003082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P04LogP2 := by
  have hBridge1 : q11EdgeS002G003082P04LogP2 = N3.frac (14829594702898031063081432449714617706023923521) (11714972579299820323813092588827208322342233485121) := rfl
  have hBridge2 : q11EdgeS002G003082P04LogP1 = N3.frac (121776823340478179280289) (3422714212332052172473761) := rfl
  have hBridge3 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt4 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge8 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge10 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge9.trans hBridge8
  have hInt11 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11714972579299820323813092588827208322342233485121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121776823340478179280289 : Int) * (121776823340478179280289 : Int) * (11714972579299820323813092588827208322342233485121 : Int) = (14829594702898031063081432449714617706023923521 : Int) * 3422714212332052172473761 * 3422714212332052172473761 := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogP1 * (q11EdgeS002G003082P04LogY ^ 2)) = N3.frac (14829594702898031063081432449714617706023923521) (11714972579299820323813092588827208322342233485121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11714972579299820323813092588827208322342233485121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11714972579299820323813092588827208322342233485121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14829594702898031063081432449714617706023923521 : Int) * 11714972579299820323813092588827208322342233485121 = (14829594702898031063081432449714617706023923521 : Int) * 11714972579299820323813092588827208322342233485121 := rfl
  have hBridge19 : (q11EdgeS002G003082P04LogP1 * (q11EdgeS002G003082P04LogY ^ 2)) = q11EdgeS002G003082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 1 q11EdgeS002G003082P04LogP1 q11EdgeS002G003082P04LogP2 q11EdgeS002G003082P04LogP1_exact hBridge19
theorem q11EdgeS002G003082P04LogP3_exact : (q11EdgeS002G003082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P04LogP3 := by
  have hBridge1 : q11EdgeS002G003082P04LogP3 = N3.frac (1805900934345704519724709342739339878729515094508597076069087758777569) (40097003144249774126788558737324301229752631691451519037718736610956410081) := rfl
  have hBridge2 : q11EdgeS002G003082P04LogP2 = N3.frac (14829594702898031063081432449714617706023923521) (11714972579299820323813092588827208322342233485121) := rfl
  have hBridge3 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt4 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge8 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge10 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge9.trans hBridge8
  have hInt11 : (11714972579299820323813092588827208322342233485121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40097003144249774126788558737324301229752631691451519037718736610956410081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14829594702898031063081432449714617706023923521 : Int) * (121776823340478179280289 : Int) * (40097003144249774126788558737324301229752631691451519037718736610956410081 : Int) = (1805900934345704519724709342739339878729515094508597076069087758777569 : Int) * 11714972579299820323813092588827208322342233485121 * 3422714212332052172473761 := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogP2 * (q11EdgeS002G003082P04LogY ^ 2)) = N3.frac (1805900934345704519724709342739339878729515094508597076069087758777569) (40097003144249774126788558737324301229752631691451519037718736610956410081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40097003144249774126788558737324301229752631691451519037718736610956410081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40097003144249774126788558737324301229752631691451519037718736610956410081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1805900934345704519724709342739339878729515094508597076069087758777569 : Int) * 40097003144249774126788558737324301229752631691451519037718736610956410081 = (1805900934345704519724709342739339878729515094508597076069087758777569 : Int) * 40097003144249774126788558737324301229752631691451519037718736610956410081 := rfl
  have hBridge19 : (q11EdgeS002G003082P04LogP2 * (q11EdgeS002G003082P04LogY ^ 2)) = q11EdgeS002G003082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 2 q11EdgeS002G003082P04LogP2 q11EdgeS002G003082P04LogP3 q11EdgeS002G003082P04LogP2_exact hBridge19
theorem q11EdgeS002G003082P04LogP4_exact : (q11EdgeS002G003082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P04LogP4 := by
  have hBridge1 : q11EdgeS002G003082P04LogP4 = N3.frac (219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441) (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641) := rfl
  have hBridge2 : q11EdgeS002G003082P04LogP3 = N3.frac (1805900934345704519724709342739339878729515094508597076069087758777569) (40097003144249774126788558737324301229752631691451519037718736610956410081) := rfl
  have hBridge3 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt4 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge8 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge10 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge9.trans hBridge8
  have hInt11 : (40097003144249774126788558737324301229752631691451519037718736610956410081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1805900934345704519724709342739339878729515094508597076069087758777569 : Int) * (121776823340478179280289 : Int) * (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 : Int) = (219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441 : Int) * 40097003144249774126788558737324301229752631691451519037718736610956410081 * 3422714212332052172473761 := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogP3 * (q11EdgeS002G003082P04LogY ^ 2)) = N3.frac (219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441) (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441 : Int) * 137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 = (219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441 : Int) * 137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 := rfl
  have hBridge19 : (q11EdgeS002G003082P04LogP3 * (q11EdgeS002G003082P04LogY ^ 2)) = q11EdgeS002G003082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 3 q11EdgeS002G003082P04LogP3 q11EdgeS002G003082P04LogP4 q11EdgeS002G003082P04LogP3_exact hBridge19
theorem q11EdgeS002G003082P04LogP5_exact : (q11EdgeS002G003082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P04LogP5 := by
  have hBridge1 : q11EdgeS002G003082P04LogP5 = N3.frac (26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449) (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801) := rfl
  have hBridge2 : q11EdgeS002G003082P04LogP4 = N3.frac (219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441) (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641) := rfl
  have hBridge3 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt4 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge8 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge10 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge9.trans hBridge8
  have hInt11 : (137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (219916879052221342195414136691976719998181995078774666311299924401570360637393497986857037441 : Int) * (121776823340478179280289 : Int) * (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 : Int) = (26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449 : Int) * 137240582533746684985284453025169122225602995802407843770159831128952839224331432512262065728384641 * 3422714212332052172473761 := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogP4 * (q11EdgeS002G003082P04LogY ^ 2)) = N3.frac (26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449) (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449 : Int) * 469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 = (26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449 : Int) * 469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 := rfl
  have hBridge19 : (q11EdgeS002G003082P04LogP4 * (q11EdgeS002G003082P04LogY ^ 2)) = q11EdgeS002G003082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 4 q11EdgeS002G003082P04LogP4 q11EdgeS002G003082P04LogP5 q11EdgeS002G003082P04LogP4_exact hBridge19
theorem q11EdgeS002G003082P04LogP6_exact : (q11EdgeS002G003082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P04LogP6 := by
  have hBridge1 : q11EdgeS002G003082P04LogP6 = N3.frac (3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761) (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561) := rfl
  have hBridge2 : q11EdgeS002G003082P04LogP5 = N3.frac (26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449) (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801) := rfl
  have hBridge3 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hInt4 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge8 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge10 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge9.trans hBridge8
  have hInt11 : (469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26780778929931664718057229343935189745690919631126165462853826949402132558198320826481118088456666141484672106300449 : Int) * (121776823340478179280289 : Int) * (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 : Int) = (3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761 : Int) * 469735292346984781888915193900826602235289169454679767973022023764649670676786944363528110114346761909976562617035487904801 * 3422714212332052172473761 := rfl
  have hBridge15 : (q11EdgeS002G003082P04LogP5 * (q11EdgeS002G003082P04LogY ^ 2)) = N3.frac (3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761) (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761 : Int) * 1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 = (3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761 : Int) * 1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 := rfl
  have hBridge19 : (q11EdgeS002G003082P04LogP5 * (q11EdgeS002G003082P04LogY ^ 2)) = q11EdgeS002G003082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04LogY ^ 2) 5 q11EdgeS002G003082P04LogP5 q11EdgeS002G003082P04LogP6 q11EdgeS002G003082P04LogP5_exact hBridge19
def q11EdgeS002G003082P04LogPositive : QI := ⟨((552215570787 : Rat) / 549755813888), ((1104431143321 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P04LogPositive_exact : logPos q11EdgeS002G003082P04LogArgument q11EdgeS002G003082P04LogK = q11EdgeS002G003082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G003082P04LogArgument q11EdgeS002G003082P04LogK q11EdgeS002G003082P04LogDown q11EdgeS002G003082P04LogUp q11EdgeS002G003082P04LogY q11EdgeS002G003082P04LogH0 q11EdgeS002G003082P04LogP6 q11EdgeS002G003082P04LogPositive
    q11EdgeS002G003082P04LogDown_exact q11EdgeS002G003082P04LogUp_exact q11EdgeS002G003082P04LogY_exact q11EdgeS002G003082P04LogH0_exact q11EdgeS002G003082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P04LogDown = N3.frac (750546266543) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G003082P04LogUp = N3.frac (46909141659) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G003082P04LogY = N3.frac (-348965361233) (1850057894319) := rfl
  have hBridge7 : q11EdgeS002G003082P04LogH0 = N3.frac (61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164) (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795) := rfl
  have hBridge8 : q11EdgeS002G003082P04LogP6 = N3.frac (3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761) (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750546266543 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750546266542 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G003082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850057894319 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850057894318 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348965361233 : Int) * 1 < (0 : Int) * 1850057894319 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348965361232 rfl
  have hBridge16 : q11EdgeS002G003082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G003082P04LogY) = N3.frac (348965361233) (1850057894319) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348965361233) (1850057894319))
  have hInt18 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348965361233 : Int) * (61013289845971022917907088858262962947406194364699009640939543333460109944822265538069356675657868585076362018063719483788164 : Int) * (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 : Int) = (-21291524731113008942197968967755164401846496996858998842667817364874964242690797591473820165728868128710015264523086740871716937509846212 : Int) * 1850057894319 * 60282695851196380342410783217272747286862110080017236889871159716463374403520991193319440798007834445113658869186220947782795 := rfl
  have hBridge22 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0) = N3.frac (-21291524731113008942197968967755164401846496996858998842667817364874964242690797591473820165728868128710015264523086740871716937509846212) (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21291524731113008942197968967755164401846496996858998842667817364874964242690797591473820165728868128710015264523086740871716937509846212 : Int) * (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 : Int) = (-42583049462226017884395937935510328803692993993717997685335634729749928485381595182947640331457736257420030529046173481743433875019692424 : Int) * 1 * 111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) = N3.frac (-42583049462226017884395937935510328803692993993717997685335634729749928485381595182947640331457736257420030529046173481743433875019692424) (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2974466953857097242999269076056178462674177650056189518502686131461039229112142568395281157550725576711716573799008501309776148265357281351623322773626580606959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348965361233 : Int) * (3261278184670688586237259664821091962100378986841444153709814267823858386693653648136554958763000986656924588461074973989395562405217549761 : Int) * (2974466953857097242999269076056178462674177650056189518502686131461039229112142568395281157550725576711716573799008501309776148265357281351623322773626580606959 : Int) = (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313 : Int) * 1850057894319 * 1607769661149976272630323775741855340129440185267466067417220218058184712976112759937176964436533533180590497085492900115429529973690251063038426561 := rfl
  have hBridge32 : ((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) = N3.frac (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313) (2974466953857097242999269076056178462674177650056189518502686131461039229112142568395281157550725576711716573799008501309776148265357281351623322773626580606959) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850057894319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348965361233 : Int) * (-348965361233 : Int) * (3422714212332052172473761 : Int) = (121776823340478179280289 : Int) * 1850057894319 * 1850057894319 := rfl
  have hBridge37 : (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) = N3.frac (121776823340478179280289) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G003082P04LogY ^ 2) = (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogY) := pow_two q11EdgeS002G003082P04LogY
  have hBridge39 : (q11EdgeS002G003082P04LogY ^ 2) = N3.frac (121776823340478179280289) (3422714212332052172473761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3422714212332052172473761 - (121776823340478179280289 : Int) * 1) * (3422714212332052172473761 : Int) = (3300937388991573993193472 : Int) * 1 * 3422714212332052172473761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2)) = N3.frac (3300937388991573993193472) (3422714212332052172473761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2974466953857097242999269076056178462674177650056189518502686131461039229112142568395281157550725576711716573799008501309776148265357281351623322773626580606959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3422714212332052172473761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2868638329466880299466011951056962374685057779016369780792629079601058930783811954300872335531891791393526141474475842696869311778332163871764726545159414611968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3300937388991573993193472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313 : Int) * 3422714212332052172473761 * (2868638329466880299466011951056962374685057779016369780792629079601058930783811954300872335531891791393526141474475842696869311778332163871764726545159414611968 : Int) = (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313 : Int) * 2974466953857097242999269076056178462674177650056189518502686131461039229112142568395281157550725576711716573799008501309776148265357281351623322773626580606959 * (3300937388991573993193472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))) = N3.frac (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313) (2868638329466880299466011951056962374685057779016369780792629079601058930783811954300872335531891791393526141474475842696869311778332163871764726545159414611968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2868638329466880299466011951056962374685057779016369780792629079601058930783811954300872335531891791393526141474475842696869311778332163871764726545159414611968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313 : Int) * (1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 : Int) = (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313 : Int) * 1 * 2868638329466880299466011951056962374685057779016369780792629079601058930783811954300872335531891791393526141474475842696869311778332163871764726545159414611968 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2)))) = N3.frac (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313) (1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G003082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G003082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G003082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G003082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((46909141659 : Int) * 1099511627776 - (750546266543 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G003082P04LogUp - q11EdgeS002G003082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750546266543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750546266543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750546266543 : Int) = (1 : Int) * 1099511627776 * (750546266543 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G003082P04LogUp - q11EdgeS002G003082P04LogDown) / q11EdgeS002G003082P04LogDown) = N3.frac (1) (750546266543) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42583049462226017884395937935510328803692993993717997685335634729749928485381595182947640331457736257420030529046173481743433875019692424 : Int) * 1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 - (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313 : Int) * 111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605) * (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) = (-210845970598867251928900784814101018471811731380275034775699816660338059741069489113360688611777442777183314558112475375393405118321956940464445863622937805879697 : Int) * 111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 * 1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) = N3.frac (-210845970598867251928900784814101018471811731380275034775699816660338059741069489113360688611777442777183314558112475375393405118321956940464445863622937805879697) (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G003082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-210845970598867251928900784814101018471811731380275034775699816660338059741069489113360688611777442777183314558112475375393405118321956940464445863622937805879697 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840) * (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 : Int) = (52898753060899179330827608369336720698911960491893620660783509027287894312284080113245378747759171922405568683296147627143906056971895694649990897767390762769580811134402266431 : Int) * 552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) + ((q11EdgeS002G003082P04LogK : Rat) * L2.lo)) = N3.frac (52898753060899179330827608369336720698911960491893620660783509027287894312284080113245378747759171922405568683296147627143906056971895694649990897767390762769580811134402266431) (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42583049462226017884395937935510328803692993993717997685335634729749928485381595182947640331457736257420030529046173481743433875019692424 : Int) * 1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 + (1138073119794909325643135391178312858871871498549327112794741313028490150728387445830561178496888058143869102053158891857705501546063936576298517815313 : Int) * 111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605) * (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) = (-210845969722550949686820604068886767264510830048933980892717939808387248709132073052502355322245335334579509787333266794461058387888720749995214699873079088088687 : Int) * 111526477350337092773235137811067203115436335627541873879699646244246767526663367586628307702688955203592133506152338599744126169476441605 * 1434319164733440149733005975528481187342528889508184890396314539800529465391905977150436167765945895696763070737237921348434655889166081935882363272579707305984 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) = N3.frac (-210845969722550949686820604068886767264510830048933980892717939808387248709132073052502355322245335334579509787333266794461058387888720749995214699873079088088687) (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750546266543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-210845969722550949686820604068886767264510830048933980892717939808387248709132073052502355322245335334579509787333266794461058387888720749995214699873079088088687 : Int) * 750546266543 + (1 : Int) * 552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840) * (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) = (-210845969721815201734911050075102299509989352932662894749807928439144829582468174283072747941582354170817527394204556801298628780342118065785040128144292527965807 : Int) * 552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 * 750546266543 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) + ((q11EdgeS002G003082P04LogUp - q11EdgeS002G003082P04LogDown) / q11EdgeS002G003082P04LogDown)) = N3.frac (-210845969721815201734911050075102299509989352932662894749807928439144829582468174283072747941582354170817527394204556801298628780342118065785040128144292527965807) (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G003082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-210845969721815201734911050075102299509989352932662894749807928439144829582468174283072747941582354170817527394204556801298628780342118065785040128144292527965807 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840) * (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 : Int) = (52898753144541380773078256915159194976133334340691330177322666462334522551363219539089032270112044409356597794499121652277161434021104533505515000981016018450096045101218822849 : Int) * 552212878422374457647207300578465257126873622460651182802581097823203844175883801202917924589889169843253782233836599719147342517328941545314709859943187312803840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) + ((q11EdgeS002G003082P04LogUp - q11EdgeS002G003082P04LogDown) / q11EdgeS002G003082P04LogDown)) + ((q11EdgeS002G003082P04LogK : Rat) * L2.hi)) = N3.frac (52898753144541380773078256915159194976133334340691330177322666462334522551363219539089032270112044409356597794499121652277161434021104533505515000981016018450096045101218822849) (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1104431141574 : Int) * 52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 ≤ (52898753060899179330827608369336720698911960491893620660783509027287894312284080113245378747759171922405568683296147627143906056971895694649990897767390762769580811134402266431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8758845653975782969459321888676943787894614378274348799144354307471927590593594662687872709584108530125271750749175442126845066420376353160813559792238451561061076332451987456 rfl
  have hInt115 : (52898753060899179330827608369336720698911960491893620660783509027287894312284080113245378747759171922405568683296147627143906056971895694649990897767390762769580811134402266431 : Int) * 1099511627776 < ((1104431141574 : Int)+1) * 52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43904278280042777215706779622178278640129069404365267480703849143990231010774718287724679608024645612946263572759716590415130195013124084128873583528149132438938923667548012543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) + ((q11EdgeS002G003082P04LogK : Rat) * L2.lo))) = N3.frac (1104431141574) 1099511627776 := root129_rdn_cert (1104431141574 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1104431143321 : Int)-1) * 52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 < (52898753144541380773078256915159194976133334340691330177322666462334522551363219539089032270112044409356597794499121652277161434021104533505515000981016018450096045101218822849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24517515394675143278402101207020423249150420959879309635832333664776094996132709683534355761590711984369084810736041553118280666532796459382798857743012292781018592274571853823 rfl
  have hInt119 : (52898753144541380773078256915159194976133334340691330177322666462334522551363219539089032270112044409356597794499121652277161434021104533505515000981016018450096045101218822849 : Int) * 1099511627776 ≤ (1104431143321 : Int) * 52663123934018560185166101510855222428023683782639616279848203451462158601368312950412552317608754143071535323508892032541975261433500437289687143320387584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28145608539343416906764000303834799178873262822760306644015869786686063605235603266878196556018042158702450512772850479423694594900703977906888285577375291218981407725428146176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) + ((q11EdgeS002G003082P04LogUp - q11EdgeS002G003082P04LogDown) / q11EdgeS002G003082P04LogDown)) + ((q11EdgeS002G003082P04LogK : Rat) * L2.hi))) = N3.frac (1104431143321) 1099511627776 := root129_rup_cert (1104431143321 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G003082P04LogPositive.lo = N3.frac (552215570787) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G003082P04LogPositive.hi = N3.frac (1104431143321) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1104431141574 : Int) * 549755813888 = (552215570787 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) + ((q11EdgeS002G003082P04LogK : Rat) * L2.lo))) = q11EdgeS002G003082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1104431143321 : Int) * 1099511627776 = (1104431143321 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G003082P04LogY * q11EdgeS002G003082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G003082P04LogY) * q11EdgeS002G003082P04LogP6) / ((1 : Rat) - (q11EdgeS002G003082P04LogY ^ 2))))) + ((q11EdgeS002G003082P04LogUp - q11EdgeS002G003082P04LogDown) / q11EdgeS002G003082P04LogDown)) + ((q11EdgeS002G003082P04LogK : Rat) * L2.hi))) = q11EdgeS002G003082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G003082P04LogValue : QI := ⟨((552215570787 : Rat) / 549755813888), ((1104431143321 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G003082P04LogValue_exact : logI q11EdgeS002G003082P04LogArgument = q11EdgeS002G003082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G003082P04LogArgument q11EdgeS002G003082P04LogK q11EdgeS002G003082P04LogPositive q11EdgeS002G003082P04LogValue q11EdgeS002G003082P04LogK_exact q11EdgeS002G003082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P04LogArgument = N3.frac (4301527444836994203330614161311058044661801) (1575379045110745365820642712480070025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1575379045110745365820642712480070025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1575379045110745365820642712480070024999999 rfl
  have hInt7 : (0 : Int) * 1575379045110745365820642712480070025000000 < (4301527444836994203330614161311058044661801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4301527444836994203330614161311058044661800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G003082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P04LogPositive.lo = N3.frac (552215570787) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G003082P04LogPositive.hi = N3.frac (1104431143321) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G003082P04LogValue.lo = N3.frac (552215570787) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G003082P04LogValue.hi = N3.frac (1104431143321) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (552215570787 : Int) * 549755813888 = (552215570787 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G003082P04LogPositive.lo = q11EdgeS002G003082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1104431143321 : Int) * 1099511627776 = (1104431143321 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G003082P04LogPositive.hi = q11EdgeS002G003082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G003082P04AtanMagnitude : Rat := ((2065872030478023074099 : Rat) / 183576138225000000000)
def q11EdgeS002G003082P04AtanReduced : Rat := ((183576138225000000000 : Rat) / 2065872030478023074099)
def q11EdgeS002G003082P04AtanRatio : Rat := ((183576138225000000000 : Rat) / 2065872030478023074099)
def q11EdgeS002G003082P04AtanDown : Rat := ((24426016663 : Rat) / 274877906944)
def q11EdgeS002G003082P04AtanUp : Rat := ((97704066653 : Rat) / 1099511627776)
def q11EdgeS002G003082P04AtanIndex : Nat := 0
theorem q11EdgeS002G003082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G003082P04AtanArgument = q11EdgeS002G003082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G003082P04AtanArgument = N3.frac (2065872030478023074099) (183576138225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (0 : Int) * 183576138225000000000 ≤ (2065872030478023074099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065872030478023074099 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G003082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G003082P04AtanMagnitude = N3.frac (2065872030478023074099) (183576138225000000000) := rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2065872030478023074099 : Int) * 183576138225000000000 = (2065872030478023074099 : Int) * 183576138225000000000 := rfl
  have hBridge11 : q11EdgeS002G003082P04AtanArgument = q11EdgeS002G003082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G003082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G003082P04AtanMagnitude = q11EdgeS002G003082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G003082P04AtanMagnitude = N3.frac (2065872030478023074099) (183576138225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt5 : (1 : Int) * 183576138225000000000 < (2065872030478023074099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882295892253023074098 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (183576138225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 183576138225000000000 * (2065872030478023074099 : Int) = (183576138225000000000 : Int) * 1 * (2065872030478023074099 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G003082P04AtanMagnitude) = N3.frac (183576138225000000000) (2065872030478023074099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G003082P04AtanReduced = N3.frac (183576138225000000000) (2065872030478023074099) := rfl
  have hInt14 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (183576138225000000000 : Int) * 2065872030478023074099 = (183576138225000000000 : Int) * 2065872030478023074099 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G003082P04AtanMagnitude) = q11EdgeS002G003082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G003082P04AtanIndex_exact : atIdx q11EdgeS002G003082P04AtanReduced = q11EdgeS002G003082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G003082P04AtanReduced = N3.frac (183576138225000000000) (2065872030478023074099) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2065872030478023074099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2065872030478023074098 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (183576138225000000000 : Int) * 8 < (1 : Int) * 2065872030478023074099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597262924678023074098 rfl
  have hBridge13 : q11EdgeS002G003082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G003082P04AtanIndex]
theorem q11EdgeS002G003082P04AtanRatio_exact : (q11EdgeS002G003082P04AtanReduced - (q11EdgeS002G003082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G003082P04AtanReduced * ((q11EdgeS002G003082P04AtanIndex : Rat) / 4)) = q11EdgeS002G003082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G003082P04AtanReduced = N3.frac (183576138225000000000) (2065872030478023074099) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G003082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G003082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G003082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((183576138225000000000 : Int) * 1 - (0 : Int) * 2065872030478023074099) * (2065872030478023074099 : Int) = (183576138225000000000 : Int) * 2065872030478023074099 * 1 := rfl
  have hBridge16 : (q11EdgeS002G003082P04AtanReduced - ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (183576138225000000000) (2065872030478023074099) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (183576138225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2065872030478023074099 * 1 := rfl
  have hBridge22 : (q11EdgeS002G003082P04AtanReduced * ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G003082P04AtanReduced * ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (183576138225000000000 : Int) * 1 * (2065872030478023074099 : Int) = (183576138225000000000 : Int) * 2065872030478023074099 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P04AtanReduced - ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P04AtanReduced * ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (183576138225000000000) (2065872030478023074099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G003082P04AtanRatio = N3.frac (183576138225000000000) (2065872030478023074099) := rfl
  have hInt35 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2065872030478023074099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (183576138225000000000 : Int) * 2065872030478023074099 = (183576138225000000000 : Int) * 2065872030478023074099 := rfl
  have hBridge38 : ((q11EdgeS002G003082P04AtanReduced - ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G003082P04AtanReduced * ((q11EdgeS002G003082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G003082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G003082P04AtanDown_exact : rdn q11EdgeS002G003082P04AtanRatio = q11EdgeS002G003082P04AtanDown := by
  have hBridge1 : q11EdgeS002G003082P04AtanRatio = N3.frac (183576138225000000000) (2065872030478023074099) := rfl
  have hInt2 : 0 < (2065872030478023074099 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (97704066652 : Int) * 2065872030478023074099 ≤ (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274383484637369153452 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 < ((97704066652 : Int)+1) * 2065872030478023074099 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1791488545840653920646 rfl
  have hBridge5 : (rdn q11EdgeS002G003082P04AtanRatio) = N3.frac (97704066652) 1099511627776 := root129_rdn_cert (97704066652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97704066652 : Int) * 274877906944 = (24426016663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G003082P04AtanRatio) = q11EdgeS002G003082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G003082P04AtanUp_exact : rup q11EdgeS002G003082P04AtanRatio = q11EdgeS002G003082P04AtanUp := by
  have hBridge1 : q11EdgeS002G003082P04AtanRatio = N3.frac (183576138225000000000) (2065872030478023074099) := rfl
  have hInt2 : 0 < (2065872030478023074099 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((97704066653 : Int)-1) * 2065872030478023074099 < (183576138225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274383484637369153451 rfl
  have hInt4 : (183576138225000000000 : Int) * 1099511627776 ≤ (97704066653 : Int) * 2065872030478023074099 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1791488545840653920647 rfl
  have hBridge5 : (rup q11EdgeS002G003082P04AtanRatio) = N3.frac (97704066653) 1099511627776 := root129_rup_cert (97704066653 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G003082P04AtanUp = N3.frac (97704066653) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (97704066653 : Int) * 1099511627776 = (97704066653 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G003082P04AtanRatio) = q11EdgeS002G003082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G003082P04AtanH0 : Rat := ((8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G003082P04AtanH1 : Rat := ((37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G003082P04AtanH2 : Rat := ((297256129141038569968164420195979045180714691774449227052868482535139253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G003082P04AtanH3 : Rat := ((561741343795438096371494489652579192067001864479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G003082P04AtanH4 : Rat := ((825766828374867174710375 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G003082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G003082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G003082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G003082P04AtanP1 : Rat := ((596630290021153655569 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G003082P04AtanP2 : Rat := ((355967702970725923313832647163931884713761 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G003082P04AtanP3 : Rat := ((212381113861588087319580567560564680828431112189701916348585009 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G003082P04AtanP4 : Rat := ((126713005558254957330015282640536201842146014516155438694516566736539827420902765121 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G003082P04AtanP5 : Rat := ((75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G003082P04AtanP6 : Rat := ((45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G003082P04AtanH6_exact : hsum (-q11EdgeS002G003082P04AtanDown ^ 2) 6 0 = q11EdgeS002G003082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge8 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (-596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G003082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G003082P04AtanH5_exact : hsum (-q11EdgeS002G003082P04AtanDown ^ 2) 5 1 = q11EdgeS002G003082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge8 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (-596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-596630290021153655569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH6)) = q11EdgeS002G003082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P04AtanDown ^ 2) 5 0 q11EdgeS002G003082P04AtanH6 q11EdgeS002G003082P04AtanH5 q11EdgeS002G003082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_70684052a1cca5a6 : q11EdgeS002G003082P04AtanH4 = N3.frac (825766828374867174710375) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanH4_exact : hsum (-q11EdgeS002G003082P04AtanDown ^ 2) 4 2 = q11EdgeS002G003082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge8 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (-596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P04AtanH4 = N3.frac (825766828374867174710375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_70684052a1cca5a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-596630290021153655569 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-596630290021153655569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH5) = N3.frac (-596630290021153655569) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-596630290021153655569 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825766828374867174710375 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH5)) = N3.frac (825766828374867174710375) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825766828374867174710375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825766828374867174710375 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH5)) = q11EdgeS002G003082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P04AtanDown ^ 2) 4 1 q11EdgeS002G003082P04AtanH5 q11EdgeS002G003082P04AtanH4 q11EdgeS002G003082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8cabdaa286f74f2c : q11EdgeS002G003082P04AtanH3 = N3.frac (561741343795438096371494489652579192067001864479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanH3_exact : hsum (-q11EdgeS002G003082P04AtanDown ^ 2) 3 3 = q11EdgeS002G003082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge8 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (-596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P04AtanH3 = N3.frac (561741343795438096371494489652579192067001864479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8cabdaa286f74f2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P04AtanH4 = N3.frac (825766828374867174710375) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_70684052a1cca5a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-596630290021153655569 : Int) * (825766828374867174710375 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-492677502303145218226679178488697420080828375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH4) = N3.frac (-492677502303145218226679178488697420080828375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-492677502303145218226679178488697420080828375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561741343795438096371494489652579192067001864479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH4)) = N3.frac (561741343795438096371494489652579192067001864479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561741343795438096371494489652579192067001864479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561741343795438096371494489652579192067001864479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH4)) = q11EdgeS002G003082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P04AtanDown ^ 2) 3 2 q11EdgeS002G003082P04AtanH4 q11EdgeS002G003082P04AtanH3 q11EdgeS002G003082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_41c531395e8c8afc : q11EdgeS002G003082P04AtanH2 = N3.frac (297256129141038569968164420195979045180714691774449227052868482535139253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanH2_exact : hsum (-q11EdgeS002G003082P04AtanDown ^ 2) 2 4 = q11EdgeS002G003082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge8 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (-596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P04AtanH2 = N3.frac (297256129141038569968164420195979045180714691774449227052868482535139253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_41c531395e8c8afc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P04AtanH3 = N3.frac (561741343795438096371494489652579192067001864479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_8cabdaa286f74f2c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-596630290021153655569 : Int) * (561741343795438096371494489652579192067001864479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-335151900865544815020688617778923945714793116536128123521669581633551 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH3) = N3.frac (-335151900865544815020688617778923945714793116536128123521669581633551) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-335151900865544815020688617778923945714793116536128123521669581633551 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297256129141038569968164420195979045180714691774449227052868482535139253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH3)) = N3.frac (297256129141038569968164420195979045180714691774449227052868482535139253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297256129141038569968164420195979045180714691774449227052868482535139253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297256129141038569968164420195979045180714691774449227052868482535139253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH3)) = q11EdgeS002G003082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P04AtanDown ^ 2) 2 3 q11EdgeS002G003082P04AtanH3 q11EdgeS002G003082P04AtanH2 q11EdgeS002G003082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_614bdde4fdcf9f9d : q11EdgeS002G003082P04AtanH1 = N3.frac (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanH1_exact : hsum (-q11EdgeS002G003082P04AtanDown ^ 2) 1 5 = q11EdgeS002G003082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge8 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (-596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P04AtanH1 = N3.frac (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_614bdde4fdcf9f9d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P04AtanH2 = N3.frac (297256129141038569968164420195979045180714691774449227052868482535139253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_41c531395e8c8afc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-596630290021153655569 : Int) * (297256129141038569968164420195979045180714691774449227052868482535139253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-177352010539983346672914942521259692000079237161144584877883464450554724540777397697413949957 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH2) = N3.frac (-177352010539983346672914942521259692000079237161144584877883464450554724540777397697413949957) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-177352010539983346672914942521259692000079237161144584877883464450554724540777397697413949957 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH2)) = N3.frac (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH2)) = q11EdgeS002G003082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P04AtanDown ^ 2) 1 4 q11EdgeS002G003082P04AtanH2 q11EdgeS002G003082P04AtanH1 q11EdgeS002G003082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9a913e39ebe73089 : q11EdgeS002G003082P04AtanH0 = N3.frac (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanH0_exact : hsum (-q11EdgeS002G003082P04AtanDown ^ 2) 0 6 = q11EdgeS002G003082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge8 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (-596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G003082P04AtanH0 = N3.frac (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a913e39ebe73089
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G003082P04AtanH1 = N3.frac (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_614bdde4fdcf9f9d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-596630290021153655569 : Int) * (37467072832121319527567961379284048724231056677785357326877992039618411695085684932571769558523 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-22353990530072229738784867545339008437968974311201711937023630047819592048670775459357609346520825664283834730364587 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH1) = N3.frac (-22353990530072229738784867545339008437968974311201711937023630047819592048670775459357609346520825664283834730364587) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-22353990530072229738784867545339008437968974311201711937023630047819592048670775459357609346520825664283834730364587 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH1)) = N3.frac (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G003082P04AtanDown ^ 2)) * q11EdgeS002G003082P04AtanH1)) = q11EdgeS002G003082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G003082P04AtanDown ^ 2) 0 5 q11EdgeS002G003082P04AtanH1 q11EdgeS002G003082P04AtanH0 q11EdgeS002G003082P04AtanH1_exact hBridge33
theorem q11EdgeS002G003082P04AtanP0_exact : (q11EdgeS002G003082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G003082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G003082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0de802f7e8d94c20 : q11EdgeS002G003082P04AtanP1 = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanP1_exact : (q11EdgeS002G003082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G003082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G003082P04AtanP1 = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0de802f7e8d94c20
  have hBridge2 : q11EdgeS002G003082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge10 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (596630290021153655569 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04AtanP0 * (q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (596630290021153655569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (596630290021153655569 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P04AtanP0 * (q11EdgeS002G003082P04AtanDown ^ 2)) = q11EdgeS002G003082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04AtanDown ^ 2) 0 q11EdgeS002G003082P04AtanP0 q11EdgeS002G003082P04AtanP1 q11EdgeS002G003082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78d8abaefce3f6ca : q11EdgeS002G003082P04AtanP2 = N3.frac (355967702970725923313832647163931884713761) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanP2_exact : (q11EdgeS002G003082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G003082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G003082P04AtanP2 = N3.frac (355967702970725923313832647163931884713761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78d8abaefce3f6ca
  have hBridge2 : q11EdgeS002G003082P04AtanP1 = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0de802f7e8d94c20
  have hBridge3 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge10 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (596630290021153655569 : Int) * (596630290021153655569 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (355967702970725923313832647163931884713761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04AtanP1 * (q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (355967702970725923313832647163931884713761) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355967702970725923313832647163931884713761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (355967702970725923313832647163931884713761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P04AtanP1 * (q11EdgeS002G003082P04AtanDown ^ 2)) = q11EdgeS002G003082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04AtanDown ^ 2) 1 q11EdgeS002G003082P04AtanP1 q11EdgeS002G003082P04AtanP2 q11EdgeS002G003082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_934819e84ce39cc7 : q11EdgeS002G003082P04AtanP3 = N3.frac (212381113861588087319580567560564680828431112189701916348585009) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanP3_exact : (q11EdgeS002G003082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G003082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G003082P04AtanP3 = N3.frac (212381113861588087319580567560564680828431112189701916348585009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_934819e84ce39cc7
  have hBridge2 : q11EdgeS002G003082P04AtanP2 = N3.frac (355967702970725923313832647163931884713761) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_78d8abaefce3f6ca
  have hBridge3 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge10 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355967702970725923313832647163931884713761 : Int) * (596630290021153655569 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (212381113861588087319580567560564680828431112189701916348585009 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04AtanP2 * (q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (212381113861588087319580567560564680828431112189701916348585009) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212381113861588087319580567560564680828431112189701916348585009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (212381113861588087319580567560564680828431112189701916348585009 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P04AtanP2 * (q11EdgeS002G003082P04AtanDown ^ 2)) = q11EdgeS002G003082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04AtanDown ^ 2) 2 q11EdgeS002G003082P04AtanP2 q11EdgeS002G003082P04AtanP3 q11EdgeS002G003082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f63095b092fe0756 : q11EdgeS002G003082P04AtanP4 = N3.frac (126713005558254957330015282640536201842146014516155438694516566736539827420902765121) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanP4_exact : (q11EdgeS002G003082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G003082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G003082P04AtanP4 = N3.frac (126713005558254957330015282640536201842146014516155438694516566736539827420902765121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f63095b092fe0756
  have hBridge2 : q11EdgeS002G003082P04AtanP3 = N3.frac (212381113861588087319580567560564680828431112189701916348585009) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_934819e84ce39cc7
  have hBridge3 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge10 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212381113861588087319580567560564680828431112189701916348585009 : Int) * (596630290021153655569 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (126713005558254957330015282640536201842146014516155438694516566736539827420902765121 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04AtanP3 * (q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (126713005558254957330015282640536201842146014516155438694516566736539827420902765121) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126713005558254957330015282640536201842146014516155438694516566736539827420902765121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (126713005558254957330015282640536201842146014516155438694516566736539827420902765121 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P04AtanP3 * (q11EdgeS002G003082P04AtanDown ^ 2)) = q11EdgeS002G003082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04AtanDown ^ 2) 3 q11EdgeS002G003082P04AtanP3 q11EdgeS002G003082P04AtanP4 q11EdgeS002G003082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b7bcd7db45bdb217 : q11EdgeS002G003082P04AtanP5 = N3.frac (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanP5_exact : (q11EdgeS002G003082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G003082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G003082P04AtanP5 = N3.frac (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b7bcd7db45bdb217
  have hBridge2 : q11EdgeS002G003082P04AtanP4 = N3.frac (126713005558254957330015282640536201842146014516155438694516566736539827420902765121) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f63095b092fe0756
  have hBridge3 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge10 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126713005558254957330015282640536201842146014516155438694516566736539827420902765121 : Int) * (596630290021153655569 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04AtanP4 * (q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P04AtanP4 * (q11EdgeS002G003082P04AtanDown ^ 2)) = q11EdgeS002G003082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04AtanDown ^ 2) 4 q11EdgeS002G003082P04AtanP4 q11EdgeS002G003082P04AtanP5 q11EdgeS002G003082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f8e9c2b9d9a5d0fc : q11EdgeS002G003082P04AtanP6 = N3.frac (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanP6_exact : (q11EdgeS002G003082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G003082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G003082P04AtanP6 = N3.frac (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f8e9c2b9d9a5d0fc
  have hBridge2 : q11EdgeS002G003082P04AtanP5 = N3.frac (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b7bcd7db45bdb217
  have hBridge3 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24426016663 : Int) * (24426016663 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (596630290021153655569 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G003082P04AtanDown ^ 2) = (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanDown) := pow_two q11EdgeS002G003082P04AtanDown
  have hBridge10 : (q11EdgeS002G003082P04AtanDown ^ 2) = N3.frac (596630290021153655569) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75600817255673710361436751718301015015062198514362249172267466958036009292392334692056593774409340608849 : Int) * (596630290021153655569 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G003082P04AtanP5 * (q11EdgeS002G003082P04AtanDown ^ 2)) = N3.frac (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G003082P04AtanP5 * (q11EdgeS002G003082P04AtanDown ^ 2)) = q11EdgeS002G003082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G003082P04AtanDown ^ 2) 5 q11EdgeS002G003082P04AtanP5 q11EdgeS002G003082P04AtanP6 q11EdgeS002G003082P04AtanP5_exact hBridge19
def q11EdgeS002G003082P04AtanSeries : QI := ⟨((204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Rat) / (45045 * 2 ^ 494)), ((204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G003082P04AtanShifted : QI := ⟨((204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Rat) / (45045 * 2 ^ 494)), ((204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G003082P04AtanPositive : QI := ⟨((65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813 : Rat) / (859165191650390625 * 2 ^ 494)), ((65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G003082P04AtanValue : QI := ⟨((1629660715995 : Rat) / 1099511627776), ((1629660715997 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e3b06650352a119e : q11EdgeS002G003082P04AtanSeries.lo = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0264b66c741afcda : q11EdgeS002G003082P04AtanSeries.hi = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanSeries_exact : atser q11EdgeS002G003082P04AtanRatio = q11EdgeS002G003082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G003082P04AtanRatio q11EdgeS002G003082P04AtanDown q11EdgeS002G003082P04AtanUp q11EdgeS002G003082P04AtanH0 q11EdgeS002G003082P04AtanP6 q11EdgeS002G003082P04AtanSeries
    q11EdgeS002G003082P04AtanDown_exact q11EdgeS002G003082P04AtanUp_exact q11EdgeS002G003082P04AtanH0_exact q11EdgeS002G003082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P04AtanDown = N3.frac (24426016663) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G003082P04AtanUp = N3.frac (97704066653) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G003082P04AtanH0 = N3.frac (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_9a913e39ebe73089
  have hBridge7 : q11EdgeS002G003082P04AtanP6 = N3.frac (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f8e9c2b9d9a5d0fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24426016663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24426016663 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G003082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (24426016663 : Int) * (8510642976376607174670394754142012356224612061448971582090528660309144529091193897575044426476993717797901539420455253 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (207881107153818922211904413797460582081494265983663359788356725431190230998856790388731950454092326937077862668317391372823880739 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanH0) = N3.frac (207881107153818922211904413797460582081494265983663359788356725431190230998856790388731950454092326937077862668317391372823880739) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24426016663 : Int) * (45105737525088843607281447474382032441558022453153240983186921287424743397337115358369337100129574331125560313865996499530081 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1101753496384724474506857664140014790045302830122049201147778242210306194581855609571882644516029082071170015771702340446621430175739703 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanP6) = N3.frac (1101753496384724474506857664140014790045302830122049201147778242210306194581855609571882644516029082071170015771702340446621430175739703) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1101753496384724474506857664140014790045302830122049201147778242210306194581855609571882644516029082071170015771702340446621430175739703 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1101753496384724474506857664140014790045302830122049201147778242210306194581855609571882644516029082071170015771702340446621430175739703 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanP6) / (13 : Rat)) = N3.frac (1101753496384724474506857664140014790045302830122049201147778242210306194581855609571882644516029082071170015771702340446621430175739703) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((207881107153818922211904413797460582081494265983663359788356725431190230998856790388731950454092326937077862668317391372823880739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1101753496384724474506857664140014790045302830122049201147778242210306194581855609571882644516029082071170015771702340446621430175739703 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanH0) - ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanP6) / (13 : Rat))) = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((207881107153818922211904413797460582081494265983663359788356725431190230998856790388731950454092326937077862668317391372823880739 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1101753496384724474506857664140014790045302830122049201147778242210306194581855609571882644516029082071170015771702340446621430175739703 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (204191680751769580508106353369628976791540563999198692741302404942830893959075240704503219635456716741587327378651158939701938914089517143465411005550447 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanH0) + ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanP6) / (13 : Rat))) = N3.frac (204191680751769580508106353369628976791540563999198692741302404942830893959075240704503219635456716741587327378651158939701938914089517143465411005550447) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((97704066653 : Int) * 274877906944 - (24426016663 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G003082P04AtanUp - q11EdgeS002G003082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((204191680751769580508106353369628976791540563999198692741302404942830893959075240704503219635456716741587327378651158939701938914089517143465411005550447 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanH0) + ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P04AtanUp - q11EdgeS002G003082P04AtanDown)) = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G003082P04AtanSeries.lo = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3b06650352a119e
  have hBridge52 : q11EdgeS002G003082P04AtanSeries.hi = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0264b66c741afcda
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanH0) - ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanP6) / (13 : Rat))) = q11EdgeS002G003082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanH0) + ((q11EdgeS002G003082P04AtanDown * q11EdgeS002G003082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G003082P04AtanUp - q11EdgeS002G003082P04AtanDown)) = q11EdgeS002G003082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1080199a7df80d12 : q11EdgeS002G003082P04AtanShifted.lo = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e00c891770b16908 : q11EdgeS002G003082P04AtanShifted.hi = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanShifted_exact : atanS q11EdgeS002G003082P04AtanReduced = q11EdgeS002G003082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G003082P04AtanReduced q11EdgeS002G003082P04AtanRatio q11EdgeS002G003082P04AtanIndex q11EdgeS002G003082P04AtanSeries q11EdgeS002G003082P04AtanShifted
    q11EdgeS002G003082P04AtanIndex_exact q11EdgeS002G003082P04AtanRatio_exact q11EdgeS002G003082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P04AtanSeries.lo = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3b06650352a119e
  have hBridge5 : q11EdgeS002G003082P04AtanSeries.hi = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0264b66c741afcda
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G003082P04AtanSeries.lo) = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G003082P04AtanSeries.hi) = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G003082P04AtanShifted.lo = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1080199a7df80d12
  have hBridge17 : q11EdgeS002G003082P04AtanShifted.hi = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e00c891770b16908
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G003082P04AtanSeries.lo) = q11EdgeS002G003082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G003082P04AtanSeries.hi) = q11EdgeS002G003082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G003082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4b7245d3e123bd25 : q11EdgeS002G003082P04AtanPositive.lo = N3.frac (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af50ca8b3942a8fc : q11EdgeS002G003082P04AtanPositive.hi = N3.frac (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G003082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G003082P04AtanPositive_exact : atanP q11EdgeS002G003082P04AtanMagnitude = q11EdgeS002G003082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G003082P04AtanMagnitude q11EdgeS002G003082P04AtanReduced q11EdgeS002G003082P04AtanShifted q11EdgeS002G003082P04AtanPositive
    q11EdgeS002G003082P04AtanReduced_exact q11EdgeS002G003082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P04AtanMagnitude = N3.frac (2065872030478023074099) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (1 : Int) * 183576138225000000000 < (2065872030478023074099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1882295892253023074098 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G003082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G003082P04AtanShifted.lo = N3.frac (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1080199a7df80d12
  have hBridge24 : q11EdgeS002G003082P04AtanShifted.hi = N3.frac (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e00c891770b16908
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (204191680753864969329603672562255811410824734511196118347200660432455196424489122095419572240655326397869022086534969997990211553130545375808511625039727 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P04AtanShifted.hi) = N3.frac (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (204191680751761945356376407229020644267928073696703678792689659141866939855856723282574767376082383594860831297112405731492641016870222056954293129408657 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P04AtanShifted.lo) = N3.frac (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G003082P04AtanPositive.lo = N3.frac (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b7245d3e123bd25
  have hBridge46 : q11EdgeS002G003082P04AtanPositive.hi = N3.frac (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af50ca8b3942a8fc
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G003082P04AtanShifted.hi) = q11EdgeS002G003082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G003082P04AtanShifted.lo) = q11EdgeS002G003082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G003082P04AtanValue_exact : atanI q11EdgeS002G003082P04AtanArgument = q11EdgeS002G003082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G003082P04AtanArgument q11EdgeS002G003082P04AtanMagnitude q11EdgeS002G003082P04AtanPositive q11EdgeS002G003082P04AtanValue
    q11EdgeS002G003082P04AtanMagnitude_exact q11EdgeS002G003082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P04AtanArgument = N3.frac (2065872030478023074099) (183576138225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (183576138225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183576138224999999999 rfl
  have hInt7 : (0 : Int) * 183576138225000000000 ≤ (2065872030478023074099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065872030478023074099 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G003082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G003082P04AtanPositive.lo = N3.frac (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b7245d3e123bd25
  have hBridge10 : q11EdgeS002G003082P04AtanPositive.hi = N3.frac (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af50ca8b3942a8fc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1629660715995 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28253514353764886718566032379924544975424349382855177458135856769837781647629178957298405683816435941680253810514991486043894082664801911916630322331384978296052645888 rfl
  have hInt13 : (65131623213397744674275830756029371213615401128114078642325693666651558569276247236722471372365037389219746245873061676094209735154201403265980772907616768310919164813 : Int) * 1099511627776 < ((1629660715995 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15689974224042572675991482375085822600339901659752205507629994869638740219600928029676340695088250258599247474598683929057810312483179591715194983268615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G003082P04AtanPositive.lo) = N3.frac (1629660715995) 1099511627776 := root129_rdn_cert (1629660715995 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1629660715997 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 28413635332554370086962204605639140021677519831389561633401183404390114224928898377677590185070254149963113451659440544340391039617378134287355440426226466087675887615 rfl
  have hInt17 : (65131623213437856673496617560285351243263677380144067452908658470650534826005566279405571847923053440874594319912027937496027822181658881729547356399757394518043135091 : Int) * 1099511627776 ≤ (1629660715997 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15529853245253089307595310149371227554086731211217821332364668235086407642301208609297156193834432050316387833454234870761313355530603369344469865173773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G003082P04AtanPositive.hi) = N3.frac (1629660715997) 1099511627776 := root129_rup_cert (1629660715997 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G003082P04AtanValue.lo = N3.frac (1629660715995) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G003082P04AtanValue.hi = N3.frac (1629660715997) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629660715995 : Int) * 1099511627776 = (1629660715995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G003082P04AtanPositive.lo) = q11EdgeS002G003082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629660715997 : Int) * 1099511627776 = (1629660715997 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G003082P04AtanPositive.hi) = q11EdgeS002G003082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G003082P04 : EV := ⟨⟨((-662456859633 : Rat) / 1099511627776), ((-331228429097 : Rat) / 549755813888)⟩, ⟨((552215570787 : Rat) / 1099511627776), ((1104431143321 : Rat) / 2199023255552)⟩, ⟨((1629660715995 : Rat) / 1099511627776), ((1629660715997 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G003082P04AtU_exact : edge q11EdgeS002G003082P04U q11EdgeS002G003082Y = q11EdgeS002G003082P04 := by
  refine q11Edge082_exact q11EdgeS002G003082P04U q11EdgeS002G003082Y q11EdgeS002G003082P04LogArgument q11EdgeS002G003082P04AtanArgument q11EdgeS002G003082P04LogValue q11EdgeS002G003082P04AtanValue q11EdgeS002G003082P04
    q11EdgeS002G003082P04LogArgument_exact q11EdgeS002G003082P04AtanArgument_exact q11EdgeS002G003082P04LogValue_exact q11EdgeS002G003082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G003082P04U = N3.frac (2065872030478023074099) (1255141045903107005000) := rfl
  have hBridge5 : q11EdgeS002G003082Y = N3.frac (36715227645000000) (251028209180621401) := rfl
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
  have hInt17 : 0 < (1255141045903107005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1255141045903107004999 rfl
  have hInt18 : (0 : Int) * 1255141045903107005000 ≤ (2065872030478023074099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2065872030478023074099 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G003082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251028209180621401 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251028209180621400 rfl
  have hInt22 : (0 : Int) * 251028209180621401 ≤ (36715227645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36715227645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G003082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G003082P04LogValue.lo = N3.frac (552215570787) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G003082P04LogValue.hi = N3.frac (1104431143321) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (552215570787 : Int) * (1099511627776 : Int) = (552215570787 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.lo) = N3.frac (552215570787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1104431143321 : Int) * (2199023255552 : Int) = (1104431143321 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.hi) = N3.frac (1104431143321) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G003082P04AtanValue.lo = N3.frac (1629660715995) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G003082P04AtanValue.hi = N3.frac (1629660715997) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((552215570787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-547296056989 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.lo) - (1 : Rat)) = N3.frac (-547296056989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2065872030478023074099 : Int) * (-547296056989 : Int) * (1380042174469396319043458170880000 : Int) = (-1130643616524481261274143273827911 : Int) * 1255141045903107005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.lo) - (1 : Rat))) = N3.frac (-1130643616524481261274143273827911) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (36715227645000000 : Int) * (1629660715995 : Int) * (4312631795216863497010806784 : Int) = (934896315185470588777734375 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.lo) = N3.frac (934896315185470588777734375) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1380042174469396319043458170880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1130643616524481261274143273827911 : Int) * 4312631795216863497010806784 + (934896315185470588777734375 : Int) * 1380042174469396319043458170880000) * (1380042174469396319043458170880000 : Int) = (-831476795665130672865268273827911 : Int) * 1380042174469396319043458170880000 * 4312631795216863497010806784 := rfl
  have hBridge57 : ((q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.lo)) = N3.frac (-831476795665130672865268273827911) (1380042174469396319043458170880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1104431143321 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1094592112231 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1094592112231) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1255141045903107005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2065872030478023074099 : Int) * (-1094592112231 : Int) * (2760084348938792638086916341760000 : Int) = (-2261287229439884085303180237204869 : Int) * 1255141045903107005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2261287229439884085303180237204869) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251028209180621401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (36715227645000000 : Int) * (1629660715997 : Int) * (4312631795216863497010806784 : Int) = (934896315186617939641640625 : Int) * 251028209180621401 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.hi) = N3.frac (934896315186617939641640625) (4312631795216863497010806784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4312631795216863497010806784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2760084348938792638086916341760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2261287229439884085303180237204869 : Int) * 4312631795216863497010806784 + (934896315186617939641640625 : Int) * 2760084348938792638086916341760000) * (2760084348938792638086916341760000 : Int) = (-1662953587720448603932530237204869 : Int) * 2760084348938792638086916341760000 * 4312631795216863497010806784 := rfl
  have hBridge77 : ((q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.hi)) = N3.frac (-1662953587720448603932530237204869) (2760084348938792638086916341760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1380042174469396319043458170880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-662456859633 : Int) * 1380042174469396319043458170880000 ≤ (-831476795665130672865268273827911 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352606852981780642102965975384064 rfl
  have hInt80 : (-831476795665130672865268273827911 : Int) * 1099511627776 < ((-662456859633 : Int)+1) * 1380042174469396319043458170880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027435321487615676940492195495935 rfl
  have hBridge81 : (rdn ((q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.lo))) = N3.frac (-662456859633) 1099511627776 := root129_rdn_cert (-662456859633 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2760084348938792638086916341760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-662456858194 : Int)-1) * 2760084348938792638086916341760000 < (-1662953587720448603932530237204869 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735003632851259110667566140358655 rfl
  have hInt84 : (-1662953587720448603932530237204869 : Int) * 1099511627776 ≤ (-662456858194 : Int) * 2760084348938792638086916341760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2025080716087533527419350201401344 rfl
  have hBridge85 : (rup ((q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.hi))) = N3.frac (-662456858194) 1099511627776 := root129_rup_cert (-662456858194 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G003082P04.g.lo = N3.frac (-662456859633) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-662456859633 : Int) * 1099511627776 = (-662456859633 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.lo))) = q11EdgeS002G003082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G003082P04.g.hi = N3.frac (-331228429097) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-662456858194 : Int) * 549755813888 = (-331228429097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G003082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G003082Y * q11EdgeS002G003082P04AtanValue.hi))) = q11EdgeS002G003082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G003082P04.l.lo = N3.frac (552215570787) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (552215570787 : Int) * 1099511627776 = (552215570787 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.lo) = q11EdgeS002G003082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G003082P04.l.hi = N3.frac (1104431143321) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1104431143321 : Int) * 2199023255552 = (1104431143321 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G003082P04LogValue.hi) = q11EdgeS002G003082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G003082P04.a.lo = N3.frac (1629660715995) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1629660715995 : Int) * 1099511627776 = (1629660715995 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G003082P04AtanValue.lo = q11EdgeS002G003082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G003082P04.a.hi = N3.frac (1629660715997) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1629660715997 : Int) * 1099511627776 = (1629660715997 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G003082P04AtanValue.hi = q11EdgeS002G003082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G003082P04_exact : edge (q11EdgeS002G003082X - pinnedEdge 4) q11EdgeS002G003082Y = q11EdgeS002G003082P04 := by
  rw [q11EdgeS002G003082P04U_exact]
  exact q11EdgeS002G003082P04AtU_exact

end Li2Lean.P0.Q11Data
end
