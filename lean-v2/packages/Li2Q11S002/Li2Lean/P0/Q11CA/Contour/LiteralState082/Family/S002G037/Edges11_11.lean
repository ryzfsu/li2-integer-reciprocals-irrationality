/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G037.Coordinates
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
def q11EdgeS002G037082F02U : Rat := ((24627942818605772356949 : Rat) / 5040830206232774005000)
def q11EdgeS002G037082F02LogArgument : Rat := ((607606155899042085857799574033007546668588601 : Rat) / 25409969168068750907205373797403740025000000)
def q11EdgeS002G037082F02AtanArgument : Rat := ((24627942818605772356949 : Rat) / 1034692428950000000000)
theorem q11EdgeS002G037082F02U_exact : q11EdgeS002G037082X + frequencyEdge 2 = q11EdgeS002G037082F02U := by
  have hBridge1 : q11EdgeS002G037082X = N3.frac (12025867303023837344449) (5040830206232774005000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025867303023837344449 : Int) * 2 + (5 : Int) * 5040830206232774005000) * (5040830206232774005000 : Int) = (24627942818605772356949 : Int) * 5040830206232774005000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G037082X + frequencyEdge 2) = N3.frac (24627942818605772356949) (5040830206232774005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G037082F02U = N3.frac (24627942818605772356949) (5040830206232774005000) := rfl
  have hInt9 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24627942818605772356949 : Int) * 5040830206232774005000 = (24627942818605772356949 : Int) * 5040830206232774005000 := rfl
  have hBridge12 : (q11EdgeS002G037082X + frequencyEdge 2) = q11EdgeS002G037082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G037082F02LogArgument_exact : q11EdgeS002G037082F02U ^ 2 + q11EdgeS002G037082Y ^ 2 = q11EdgeS002G037082F02LogArgument := by
  have hBridge1 : q11EdgeS002G037082F02U = N3.frac (24627942818605772356949) (5040830206232774005000) := rfl
  have hInt2 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24627942818605772356949 : Int) * (24627942818605772356949 : Int) * (25409969168068750907205373797403740025000000 : Int) = (606535567476515635059697074033007546668588601 : Int) * 5040830206232774005000 * 5040830206232774005000 := rfl
  have hBridge6 : (q11EdgeS002G037082F02U * q11EdgeS002G037082F02U) = N3.frac (606535567476515635059697074033007546668588601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02U ^ 2) = (q11EdgeS002G037082F02U * q11EdgeS002G037082F02U) := pow_two q11EdgeS002G037082F02U
  have hBridge8 : (q11EdgeS002G037082F02U ^ 2) = N3.frac (606535567476515635059697074033007546668588601) (25409969168068750907205373797403740025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt10 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (206938485790000000 : Int) * (206938485790000000 : Int) * (1016398766722750036288214951896149601 : Int) = (42823536901058031924100000000000000 : Int) * 1008166041246554801 * 1008166041246554801 := rfl
  have hBridge14 : (q11EdgeS002G037082Y * q11EdgeS002G037082Y) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G037082Y ^ 2) = (q11EdgeS002G037082Y * q11EdgeS002G037082Y) := pow_two q11EdgeS002G037082Y
  have hBridge16 : (q11EdgeS002G037082Y ^ 2) = N3.frac (42823536901058031924100000000000000) (1016398766722750036288214951896149601) := hBridge15.trans hBridge14
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016398766722750036288214951896149601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((606535567476515635059697074033007546668588601 : Int) * 1016398766722750036288214951896149601 + (42823536901058031924100000000000000 : Int) * 25409969168068750907205373797403740025000000) * (25409969168068750907205373797403740025000000 : Int) = (607606155899042085857799574033007546668588601 : Int) * 25409969168068750907205373797403740025000000 * 1016398766722750036288214951896149601 := rfl
  have hBridge21 : ((q11EdgeS002G037082F02U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = N3.frac (607606155899042085857799574033007546668588601) (25409969168068750907205373797403740025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G037082F02LogArgument = N3.frac (607606155899042085857799574033007546668588601) (25409969168068750907205373797403740025000000) := rfl
  have hInt23 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607606155899042085857799574033007546668588601 : Int) * 25409969168068750907205373797403740025000000 = (607606155899042085857799574033007546668588601 : Int) * 25409969168068750907205373797403740025000000 := rfl
  have hBridge26 : ((q11EdgeS002G037082F02U ^ 2) + (q11EdgeS002G037082Y ^ 2)) = q11EdgeS002G037082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G037082F02AtanArgument_exact : q11EdgeS002G037082F02U / q11EdgeS002G037082Y = q11EdgeS002G037082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G037082F02U = N3.frac (24627942818605772356949) (5040830206232774005000) := rfl
  have hBridge2 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
  have hInt3 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (206938485790000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24627942818605772356949 : Int) * 1008166041246554801 * (1034692428950000000000 : Int) = (24627942818605772356949 : Int) * 5040830206232774005000 * (206938485790000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G037082F02U / q11EdgeS002G037082Y) = N3.frac (24627942818605772356949) (1034692428950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G037082F02AtanArgument = N3.frac (24627942818605772356949) (1034692428950000000000) := rfl
  have hInt10 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24627942818605772356949 : Int) * 1034692428950000000000 = (24627942818605772356949 : Int) * 1034692428950000000000 := rfl
  have hBridge13 : (q11EdgeS002G037082F02U / q11EdgeS002G037082Y) = q11EdgeS002G037082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G037082F02LogK : Int := 5
def q11EdgeS002G037082F02LogDown : Rat := ((205403521049 : Rat) / 274877906944)
def q11EdgeS002G037082F02LogUp : Rat := ((821614084197 : Rat) / 1099511627776)
def q11EdgeS002G037082F02LogY : Rat := ((-69474385895 : Rat) / 480281427993)
theorem q11EdgeS002G037082F02LogK_exact : logRed q11EdgeS002G037082F02LogArgument = q11EdgeS002G037082F02LogK := by
  have hBridge1 : q11EdgeS002G037082F02LogArgument = N3.frac (607606155899042085857799574033007546668588601) (25409969168068750907205373797403740025000000) := rfl
  have hInt2 : (25409969168068750907205373797403740025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4902620838104157136060147282652083800371401 : Int) * 607606155899042085857799574033007546668588601 + (-117232043123231036503638281316799060926779371 : Int) * 25409969168068750907205373797403740025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G037082F02LogArgument.num = (607606155899042085857799574033007546668588601 : Int) ∧ q11EdgeS002G037082F02LogArgument.den = (25409969168068750907205373797403740025000000 : Nat) := N3.canonical hInt2 (4902620838104157136060147282652083800371401) (-117232043123231036503638281316799060926779371) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 607606155899042085857799574033007546668588601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (607606155899042085857799574033007546668588601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 607606155899042085857799574033007546668588601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25409969168068750907205373797403740025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25409969168068750907205373797403740025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25409969168068750907205373797403740025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (406559506689100014515285980758459840400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (607606155899042085857799574033007546668588601 : Int) * 1 * (406559506689100014515285980758459840400000000 : Int) = (607606155899042085857799574033007546668588601 : Int) * 25409969168068750907205373797403740025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G037082F02LogArgument / pow2z (4 : Int)) = N3.frac (607606155899042085857799574033007546668588601) (406559506689100014515285980758459840400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (406559506689100014515285980758459840400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406559506689100014515285980758459840399999999 rfl
  have hInt41 : (4 : Int) * 406559506689100014515285980758459840400000000 < (607606155899042085857799574033007546668588601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196580440940726199512254799065183278405765802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G037082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G037082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G037082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 607606155899042085857799574033007546668588601 : Int) - (Nat.log2 25409969168068750907205373797403740025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G037082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G037082F02LogDown_exact : rdn (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK) = q11EdgeS002G037082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogArgument = N3.frac (607606155899042085857799574033007546668588601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813119013378200029030571961516919680800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607606155899042085857799574033007546668588601 : Int) * 1 * (813119013378200029030571961516919680800000000 : Int) = (607606155899042085857799574033007546668588601 : Int) * 25409969168068750907205373797403740025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK) = N3.frac (607606155899042085857799574033007546668588601) (813119013378200029030571961516919680800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813119013378200029030571961516919680800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821614084196 : Int) * 813119013378200029030571961516919680800000000 ≤ (607606155899042085857799574033007546668588601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188899497785563062792230291091494057188581376 rfl
  have hInt18 : (607606155899042085857799574033007546668588601 : Int) * 1099511627776 < ((821614084196 : Int)+1) * 813119013378200029030571961516919680800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624219515592636966238341670425425623611418623 rfl
  have hBridge19 : (rdn (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK)) = N3.frac (821614084196) 1099511627776 := root129_rdn_cert (821614084196 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F02LogDown = N3.frac (205403521049) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821614084196 : Int) * 274877906944 = (205403521049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK)) = q11EdgeS002G037082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F02LogUp_exact : rup (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK) = q11EdgeS002G037082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G037082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G037082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G037082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogArgument = N3.frac (607606155899042085857799574033007546668588601) (25409969168068750907205373797403740025000000) := rfl
  have hInt10 : (25409969168068750907205373797403740025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813119013378200029030571961516919680800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (607606155899042085857799574033007546668588601 : Int) * 1 * (813119013378200029030571961516919680800000000 : Int) = (607606155899042085857799574033007546668588601 : Int) * 25409969168068750907205373797403740025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK) = N3.frac (607606155899042085857799574033007546668588601) (813119013378200029030571961516919680800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813119013378200029030571961516919680800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821614084197 : Int)-1) * 813119013378200029030571961516919680800000000 < (607606155899042085857799574033007546668588601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188899497785563062792230291091494057188581375 rfl
  have hInt18 : (607606155899042085857799574033007546668588601 : Int) * 1099511627776 ≤ (821614084197 : Int) * 813119013378200029030571961516919680800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 624219515592636966238341670425425623611418624 rfl
  have hBridge19 : (rup (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK)) = N3.frac (821614084197) 1099511627776 := root129_rup_cert (821614084197 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G037082F02LogUp = N3.frac (821614084197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821614084197 : Int) * 1099511627776 = (821614084197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G037082F02LogArgument / pow2z q11EdgeS002G037082F02LogK)) = q11EdgeS002G037082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G037082F02LogY_exact : logCoordinate q11EdgeS002G037082F02LogDown = q11EdgeS002G037082F02LogY := by
  have hBridge1 : q11EdgeS002G037082F02LogDown = N3.frac (205403521049) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((205403521049 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-69474385895 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G037082F02LogDown - (1 : Rat)) = N3.frac (-69474385895) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((205403521049 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (480281427993 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G037082F02LogDown + (1 : Rat)) = N3.frac (480281427993) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-69474385895 : Int) * 274877906944 * (480281427993 : Int) = (-69474385895 : Int) * 274877906944 * (480281427993 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G037082F02LogDown - (1 : Rat)) / (q11EdgeS002G037082F02LogDown + (1 : Rat))) = N3.frac (-69474385895) (480281427993) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G037082F02LogDown = ((q11EdgeS002G037082F02LogDown - (1 : Rat)) / (q11EdgeS002G037082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G037082F02LogDown = N3.frac (-69474385895) (480281427993) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt23 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-69474385895 : Int) * 480281427993 = (-69474385895 : Int) * 480281427993 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G037082F02LogDown = q11EdgeS002G037082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G037082F02LogH0 : Rat := ((16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716 : Rat) / 16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391)
def q11EdgeS002G037082F02LogH1 : Rat := ((24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133 : Rat) / 72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559)
def q11EdgeS002G037082F02LogH2 : Rat := ((319810773996116969784707383420794963827725413312747083169982909390083616 : Rat) / 1575122133233897763392166451139568257911666487517190803377794506376844955)
def q11EdgeS002G037082F02LogH3 : Rat := ((198328339144209201157693107953941635131862302237 : Rat) / 1365691616254628313263936818580388108908070850959)
def q11EdgeS002G037082F02LogH4 : Rat := ((95585665314234594764732 : Rat) / 845790916941649228029513)
def q11EdgeS002G037082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F02LogP1 : Rat := ((4826690295487374951025 : Rat) / 230670250074995244008049)
def q11EdgeS002G037082F02LogP2 : Rat := ((23296939208552002917514469947636621148550625 : Rat) / 53208764269660843373919616308326809437976786401)
def q11EdgeS002G037082F02LogP3 : Rat := ((112447110392477278090579212301416109389759287550455715109108140625 : Rat) / 12273678960264138416042855463425207204506492110523564701645151997741649)
def q11EdgeS002G037082F02LogP4 : Rat := ((542747376486967624088251196881811099057495279457878898350859374827915666943538187890625 : Rat) / 2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801)
def q11EdgeS002G037082F02LogP5 : Rat := ((2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625 : Rat) / 653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249)
def q11EdgeS002G037082F02LogP6 : Rat := ((12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625 : Rat) / 150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201)
theorem q11EdgeS002G037082F02LogH6_exact : hsum (q11EdgeS002G037082F02LogY ^ 2) 6 0 = q11EdgeS002G037082F02LogH6 := by
  have hBridge1 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt2 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge6 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge8 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G037082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G037082F02LogH5_exact : hsum (q11EdgeS002G037082F02LogY ^ 2) 5 1 = q11EdgeS002G037082F02LogH5 := by
  have hBridge1 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt2 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge6 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge8 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4826690295487374951025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230670250074995244008049 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH6)) = q11EdgeS002G037082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 5 0 q11EdgeS002G037082F02LogH6 q11EdgeS002G037082F02LogH5 q11EdgeS002G037082F02LogH6_exact hBridge32
theorem q11EdgeS002G037082F02LogH4_exact : hsum (q11EdgeS002G037082F02LogY ^ 2) 4 2 = q11EdgeS002G037082F02LogH4 := by
  have hBridge1 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt2 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge6 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge8 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogH4 = N3.frac (95585665314234594764732) (845790916941649228029513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2537372750824947684088539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4826690295487374951025 : Int) * (1 : Int) * (2537372750824947684088539 : Int) = (4826690295487374951025 : Int) * 230670250074995244008049 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH5) = N3.frac (4826690295487374951025) (2537372750824947684088539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2537372750824947684088539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (845790916941649228029513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2537372750824947684088539 + (4826690295487374951025 : Int) * 9) * (845790916941649228029513 : Int) = (95585665314234594764732 : Int) * 9 * 2537372750824947684088539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH5)) = N3.frac (95585665314234594764732) (845790916941649228029513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (845790916941649228029513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (845790916941649228029513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (95585665314234594764732 : Int) * 845790916941649228029513 = (95585665314234594764732 : Int) * 845790916941649228029513 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH5)) = q11EdgeS002G037082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 4 1 q11EdgeS002G037082F02LogH5 q11EdgeS002G037082F02LogH4 q11EdgeS002G037082F02LogH5_exact hBridge32
theorem q11EdgeS002G037082F02LogH3_exact : hsum (q11EdgeS002G037082F02LogY ^ 2) 3 3 = q11EdgeS002G037082F02LogH3 := by
  have hBridge1 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt2 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge6 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge8 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogH3 = N3.frac (198328339144209201157693107953941635131862302237) (1365691616254628313263936818580388108908070850959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F02LogH4 = N3.frac (95585665314234594764732) (845790916941649228029513) := rfl
  have hInt19 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (845790916941649228029513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195098802322089759037705259797198301272581550137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4826690295487374951025 : Int) * (95585665314234594764732 : Int) * (195098802322089759037705259797198301272581550137 : Int) = (461362403159920302855406879534761979897250300 : Int) * 230670250074995244008049 * 845790916941649228029513 := rfl
  have hBridge23 : ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH4) = N3.frac (461362403159920302855406879534761979897250300) (195098802322089759037705259797198301272581550137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195098802322089759037705259797198301272581550137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1365691616254628313263936818580388108908070850959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195098802322089759037705259797198301272581550137 + (461362403159920302855406879534761979897250300 : Int) * 7) * (1365691616254628313263936818580388108908070850959 : Int) = (198328339144209201157693107953941635131862302237 : Int) * 7 * 195098802322089759037705259797198301272581550137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH4)) = N3.frac (198328339144209201157693107953941635131862302237) (1365691616254628313263936818580388108908070850959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1365691616254628313263936818580388108908070850959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1365691616254628313263936818580388108908070850959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198328339144209201157693107953941635131862302237 : Int) * 1365691616254628313263936818580388108908070850959 = (198328339144209201157693107953941635131862302237 : Int) * 1365691616254628313263936818580388108908070850959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH4)) = q11EdgeS002G037082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 3 2 q11EdgeS002G037082F02LogH4 q11EdgeS002G037082F02LogH3 q11EdgeS002G037082F02LogH4_exact hBridge32
theorem q11EdgeS002G037082F02LogH2_exact : hsum (q11EdgeS002G037082F02LogY ^ 2) 2 4 = q11EdgeS002G037082F02LogH2 := by
  have hBridge1 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt2 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge6 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge8 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogH2 = N3.frac (319810773996116969784707383420794963827725413312747083169982909390083616) (1575122133233897763392166451139568257911666487517190803377794506376844955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F02LogH3 = N3.frac (198328339144209201157693107953941635131862302237) (1365691616254628313263936818580388108908070850959) := rfl
  have hInt19 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1365691616254628313263936818580388108908070850959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315024426646779552678433290227913651582333297503438160675558901275368991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4826690295487374951025 : Int) * (198328339144209201157693107953941635131862302237 : Int) * (315024426646779552678433290227913651582333297503438160675558901275368991 : Int) = (957269469867483421254818638576262449078423161861784498884801622942925 : Int) * 230670250074995244008049 * 1365691616254628313263936818580388108908070850959 := rfl
  have hBridge23 : ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH3) = N3.frac (957269469867483421254818638576262449078423161861784498884801622942925) (315024426646779552678433290227913651582333297503438160675558901275368991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315024426646779552678433290227913651582333297503438160675558901275368991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1575122133233897763392166451139568257911666487517190803377794506376844955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315024426646779552678433290227913651582333297503438160675558901275368991 + (957269469867483421254818638576262449078423161861784498884801622942925 : Int) * 5) * (1575122133233897763392166451139568257911666487517190803377794506376844955 : Int) = (319810773996116969784707383420794963827725413312747083169982909390083616 : Int) * 5 * 315024426646779552678433290227913651582333297503438160675558901275368991 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH3)) = N3.frac (319810773996116969784707383420794963827725413312747083169982909390083616) (1575122133233897763392166451139568257911666487517190803377794506376844955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1575122133233897763392166451139568257911666487517190803377794506376844955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1575122133233897763392166451139568257911666487517190803377794506376844955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319810773996116969784707383420794963827725413312747083169982909390083616 : Int) * 1575122133233897763392166451139568257911666487517190803377794506376844955 = (319810773996116969784707383420794963827725413312747083169982909390083616 : Int) * 1575122133233897763392166451139568257911666487517190803377794506376844955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH3)) = q11EdgeS002G037082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 2 3 q11EdgeS002G037082F02LogH3 q11EdgeS002G037082F02LogH2 q11EdgeS002G037082F02LogH3_exact hBridge32
theorem q11EdgeS002G037082F02LogH1_exact : hsum (q11EdgeS002G037082F02LogY ^ 2) 1 5 = q11EdgeS002G037082F02LogH1 := by
  have hBridge1 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt2 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge6 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge8 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogH1 = N3.frac (24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133) (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F02LogH2 = N3.frac (319810773996116969784707383420794963827725413312747083169982909390083616) (1575122133233897763392166451139568257911666487517190803377794506376844955) := rfl
  have hInt19 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1575122133233897763392166451139568257911666487517190803377794506376844955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4826690295487374951025 : Int) * (319810773996116969784707383420794963827725413312747083169982909390083616 : Int) * (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) = (308725511847872781211656043732197623776164829364720893195312467347432596159957146993730981280 : Int) * 230670250074995244008049 * 1575122133233897763392166451139568257911666487517190803377794506376844955 := rfl
  have hBridge23 : ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH2) = N3.frac (308725511847872781211656043732197623776164829364720893195312467347432596159957146993730981280) (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 + (308725511847872781211656043732197623776164829364720893195312467347432596159957146993730981280 : Int) * 3) * (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) = (24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133 : Int) * 3 * 72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH2)) = N3.frac (24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133) (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133 : Int) * 72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 = (24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133 : Int) * 72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH2)) = q11EdgeS002G037082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 1 4 q11EdgeS002G037082F02LogH2 q11EdgeS002G037082F02LogH1 q11EdgeS002G037082F02LogH2_exact hBridge32
theorem q11EdgeS002G037082F02LogH0_exact : hsum (q11EdgeS002G037082F02LogY ^ 2) 0 6 = q11EdgeS002G037082F02LogH0 := by
  have hBridge1 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt2 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge6 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge8 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G037082F02LogH0 = N3.frac (16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716) (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G037082F02LogH1 = N3.frac (24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133) (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559) := rfl
  have hInt19 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4826690295487374951025 : Int) * (24530979936629417733242770257933959539370707090309722593112804819778966725831134569141813984133 : Int) * (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) = (118403442798924710729753798154197950928499152468270756511779130164756051992037220893042853848965711156031481002086325 : Int) * 230670250074995244008049 * 72666763274344634856093342642605285746783626782835005099752477057294602389013532266444249008559 := rfl
  have hBridge23 : ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH1) = N3.frac (118403442798924710729753798154197950928499152468270756511779130164756051992037220893042853848965711156031481002086325) (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 + (118403442798924710729753798154197950928499152468270756511779130164756051992037220893042853848965711156031481002086325 : Int) * 1) * (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) = (16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716 : Int) * 1 * 16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH1)) = N3.frac (16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716) (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716 : Int) * 16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 = (16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716 : Int) * 16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G037082F02LogY ^ 2) * q11EdgeS002G037082F02LogH1)) = q11EdgeS002G037082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 0 5 q11EdgeS002G037082F02LogH1 q11EdgeS002G037082F02LogH0 q11EdgeS002G037082F02LogH1_exact hBridge32
theorem q11EdgeS002G037082F02LogP0_exact : (q11EdgeS002G037082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F02LogP0 := by
  have hBridge1 : q11EdgeS002G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G037082F02LogP1_exact : (q11EdgeS002G037082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F02LogP1 := by
  have hBridge1 : q11EdgeS002G037082F02LogP1 = N3.frac (4826690295487374951025) (230670250074995244008049) := rfl
  have hBridge2 : q11EdgeS002G037082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt4 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge8 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge10 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4826690295487374951025 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 1 * 230670250074995244008049 := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogP0 * (q11EdgeS002G037082F02LogY ^ 2)) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4826690295487374951025 : Int) * 230670250074995244008049 = (4826690295487374951025 : Int) * 230670250074995244008049 := rfl
  have hBridge19 : (q11EdgeS002G037082F02LogP0 * (q11EdgeS002G037082F02LogY ^ 2)) = q11EdgeS002G037082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 0 q11EdgeS002G037082F02LogP0 q11EdgeS002G037082F02LogP1 q11EdgeS002G037082F02LogP0_exact hBridge19
theorem q11EdgeS002G037082F02LogP2_exact : (q11EdgeS002G037082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F02LogP2 := by
  have hBridge1 : q11EdgeS002G037082F02LogP2 = N3.frac (23296939208552002917514469947636621148550625) (53208764269660843373919616308326809437976786401) := rfl
  have hBridge2 : q11EdgeS002G037082F02LogP1 = N3.frac (4826690295487374951025) (230670250074995244008049) := rfl
  have hBridge3 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt4 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge8 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge10 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge9.trans hBridge8
  have hInt11 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (53208764269660843373919616308326809437976786401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4826690295487374951025 : Int) * (4826690295487374951025 : Int) * (53208764269660843373919616308326809437976786401 : Int) = (23296939208552002917514469947636621148550625 : Int) * 230670250074995244008049 * 230670250074995244008049 := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogP1 * (q11EdgeS002G037082F02LogY ^ 2)) = N3.frac (23296939208552002917514469947636621148550625) (53208764269660843373919616308326809437976786401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (53208764269660843373919616308326809437976786401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (53208764269660843373919616308326809437976786401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23296939208552002917514469947636621148550625 : Int) * 53208764269660843373919616308326809437976786401 = (23296939208552002917514469947636621148550625 : Int) * 53208764269660843373919616308326809437976786401 := rfl
  have hBridge19 : (q11EdgeS002G037082F02LogP1 * (q11EdgeS002G037082F02LogY ^ 2)) = q11EdgeS002G037082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 1 q11EdgeS002G037082F02LogP1 q11EdgeS002G037082F02LogP2 q11EdgeS002G037082F02LogP1_exact hBridge19
theorem q11EdgeS002G037082F02LogP3_exact : (q11EdgeS002G037082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F02LogP3 := by
  have hBridge1 : q11EdgeS002G037082F02LogP3 = N3.frac (112447110392477278090579212301416109389759287550455715109108140625) (12273678960264138416042855463425207204506492110523564701645151997741649) := rfl
  have hBridge2 : q11EdgeS002G037082F02LogP2 = N3.frac (23296939208552002917514469947636621148550625) (53208764269660843373919616308326809437976786401) := rfl
  have hBridge3 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt4 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge8 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge10 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge9.trans hBridge8
  have hInt11 : (53208764269660843373919616308326809437976786401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12273678960264138416042855463425207204506492110523564701645151997741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23296939208552002917514469947636621148550625 : Int) * (4826690295487374951025 : Int) * (12273678960264138416042855463425207204506492110523564701645151997741649 : Int) = (112447110392477278090579212301416109389759287550455715109108140625 : Int) * 53208764269660843373919616308326809437976786401 * 230670250074995244008049 := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogP2 * (q11EdgeS002G037082F02LogY ^ 2)) = N3.frac (112447110392477278090579212301416109389759287550455715109108140625) (12273678960264138416042855463425207204506492110523564701645151997741649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12273678960264138416042855463425207204506492110523564701645151997741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12273678960264138416042855463425207204506492110523564701645151997741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112447110392477278090579212301416109389759287550455715109108140625 : Int) * 12273678960264138416042855463425207204506492110523564701645151997741649 = (112447110392477278090579212301416109389759287550455715109108140625 : Int) * 12273678960264138416042855463425207204506492110523564701645151997741649 := rfl
  have hBridge19 : (q11EdgeS002G037082F02LogP2 * (q11EdgeS002G037082F02LogY ^ 2)) = q11EdgeS002G037082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 2 q11EdgeS002G037082F02LogP2 q11EdgeS002G037082F02LogP3 q11EdgeS002G037082F02LogP2_exact hBridge19
theorem q11EdgeS002G037082F02LogP4_exact : (q11EdgeS002G037082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F02LogP4 := by
  have hBridge1 : q11EdgeS002G037082F02LogP4 = N3.frac (542747376486967624088251196881811099057495279457878898350859374827915666943538187890625) (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801) := rfl
  have hBridge2 : q11EdgeS002G037082F02LogP3 = N3.frac (112447110392477278090579212301416109389759287550455715109108140625) (12273678960264138416042855463425207204506492110523564701645151997741649) := rfl
  have hBridge3 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt4 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge8 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge10 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge9.trans hBridge8
  have hInt11 : (12273678960264138416042855463425207204506492110523564701645151997741649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112447110392477278090579212301416109389759287550455715109108140625 : Int) * (4826690295487374951025 : Int) * (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 : Int) = (542747376486967624088251196881811099057495279457878898350859374827915666943538187890625 : Int) * 12273678960264138416042855463425207204506492110523564701645151997741649 * 230670250074995244008049 := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogP3 * (q11EdgeS002G037082F02LogY ^ 2)) = N3.frac (542747376486967624088251196881811099057495279457878898350859374827915666943538187890625) (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (542747376486967624088251196881811099057495279457878898350859374827915666943538187890625 : Int) * 2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 = (542747376486967624088251196881811099057495279457878898350859374827915666943538187890625 : Int) * 2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 := rfl
  have hBridge19 : (q11EdgeS002G037082F02LogP3 * (q11EdgeS002G037082F02LogY ^ 2)) = q11EdgeS002G037082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 3 q11EdgeS002G037082F02LogP3 q11EdgeS002G037082F02LogP4 q11EdgeS002G037082F02LogP3_exact hBridge19
theorem q11EdgeS002G037082F02LogP5_exact : (q11EdgeS002G037082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F02LogP5 := by
  have hBridge1 : q11EdgeS002G037082F02LogP5 = N3.frac (2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625) (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249) := rfl
  have hBridge2 : q11EdgeS002G037082F02LogP4 = N3.frac (542747376486967624088251196881811099057495279457878898350859374827915666943538187890625) (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801) := rfl
  have hBridge3 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt4 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge8 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge10 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge9.trans hBridge8
  have hInt11 : (2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (542747376486967624088251196881811099057495279457878898350859374827915666943538187890625 : Int) * (4826690295487374951025 : Int) * (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 : Int) = (2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625 : Int) * 2831172595104336422964675687374231912212349095435130068821525080154335158013514244147178532801 * 230670250074995244008049 := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogP4 * (q11EdgeS002G037082F02LogY ^ 2)) = N3.frac (2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625) (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625 : Int) * 653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 = (2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625 : Int) * 653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 := rfl
  have hBridge19 : (q11EdgeS002G037082F02LogP4 * (q11EdgeS002G037082F02LogY ^ 2)) = q11EdgeS002G037082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 4 q11EdgeS002G037082F02LogP4 q11EdgeS002G037082F02LogP5 q11EdgeS002G037082F02LogP4_exact hBridge19
theorem q11EdgeS002G037082F02LogP6_exact : (q11EdgeS002G037082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F02LogP6 := by
  have hBridge1 : q11EdgeS002G037082F02LogP6 = N3.frac (12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625) (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201) := rfl
  have hBridge2 : q11EdgeS002G037082F02LogP5 = N3.frac (2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625) (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249) := rfl
  have hBridge3 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hInt4 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge8 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge10 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge9.trans hBridge8
  have hInt11 : (653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2619673494990879301200253357852343931202266429484105125440336866025798885788245600433003344747785607431640625 : Int) * (4826690295487374951025 : Int) * (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 : Int) = (12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625 : Int) * 653067290518190538368118505691853779171941535107922204644312459172634957245005212279155008679983872380113638454515249 * 230670250074995244008049 := rfl
  have hBridge15 : (q11EdgeS002G037082F02LogP5 * (q11EdgeS002G037082F02LogY ^ 2)) = N3.frac (12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625) (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625 : Int) * 150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 = (12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625 : Int) * 150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 := rfl
  have hBridge19 : (q11EdgeS002G037082F02LogP5 * (q11EdgeS002G037082F02LogY ^ 2)) = q11EdgeS002G037082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02LogY ^ 2) 5 q11EdgeS002G037082F02LogP5 q11EdgeS002G037082F02LogP6 q11EdgeS002G037082F02LogP5_exact hBridge19
def q11EdgeS002G037082F02LogPositive : QI := ⟨((1745136784197 : Rat) / 549755813888), ((3490273568451 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F02LogPositive_exact : logPos q11EdgeS002G037082F02LogArgument q11EdgeS002G037082F02LogK = q11EdgeS002G037082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G037082F02LogArgument q11EdgeS002G037082F02LogK q11EdgeS002G037082F02LogDown q11EdgeS002G037082F02LogUp q11EdgeS002G037082F02LogY q11EdgeS002G037082F02LogH0 q11EdgeS002G037082F02LogP6 q11EdgeS002G037082F02LogPositive
    q11EdgeS002G037082F02LogDown_exact q11EdgeS002G037082F02LogUp_exact q11EdgeS002G037082F02LogY_exact q11EdgeS002G037082F02LogH0_exact q11EdgeS002G037082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F02LogDown = N3.frac (205403521049) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G037082F02LogUp = N3.frac (821614084197) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082F02LogY = N3.frac (-69474385895) (480281427993) := rfl
  have hBridge7 : q11EdgeS002G037082F02LogH0 = N3.frac (16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716) (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391) := rfl
  have hBridge8 : q11EdgeS002G037082F02LogP6 = N3.frac (12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625) (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (205403521049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205403521048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G037082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (480281427993 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480281427992 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-69474385895 : Int) * 1 < (0 : Int) * 480281427993 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69474385894 rfl
  have hBridge16 : q11EdgeS002G037082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G037082F02LogY) = N3.frac (69474385895) (480281427993) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-69474385895) (480281427993))
  have hInt18 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-69474385895 : Int) * (16880463899432481862178128777578444949674998553571607342382465582262386621280504336058021409968551768912281534667977716 : Int) * (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 : Int) = (-1172759863035788716390551523922489508067734704344400679020094802543652915270526977283515742546327165407696711744405904540644715820 : Int) * 480281427993 * 16762060456633557151448374979424246998746499401103336585870686452097630569288467115164978556119586057756250053665891391 := rfl
  have hBridge22 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0) = N3.frac (-1172759863035788716390551523922489508067734704344400679020094802543652915270526977283515742546327165407696711744405904540644715820) (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1172759863035788716390551523922489508067734704344400679020094802543652915270526977283515742546327165407696711744405904540644715820 : Int) * (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 : Int) = (-2345519726071577432781103047844979016135469408688801358040189605087305830541053954567031485092654330815393423488811809081289431640 : Int) * 1 * 8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) = N3.frac (-2345519726071577432781103047844979016135469408688801358040189605087305830541053954567031485092654330815393423488811809081289431640) (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72351128917512447111614292793813560144591584026855313187739447925999937412848103827312948167861336682690904061044508887531478012947594879569796814353593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69474385895 : Int) * (12644352635617971477942315116131230199737004979846392636161448904304874363294764183033970809828382738071092882014430100644775390625 : Int) * (72351128917512447111614292793813560144591584026855313187739447925999937412848103827312948167861336682690904061044508887531478012947594879569796814353593 : Int) = (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375 : Int) * 480281427993 * 150643195219630581839095612222355659003637495722363796373562865521868310659518531293135028087976122781301335100789319368053938676396149239201 := rfl
  have hBridge32 : ((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) = N3.frac (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375) (72351128917512447111614292793813560144591584026855313187739447925999937412848103827312948167861336682690904061044508887531478012947594879569796814353593) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (480281427993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-69474385895 : Int) * (-69474385895 : Int) * (230670250074995244008049 : Int) = (4826690295487374951025 : Int) * 480281427993 * 480281427993 := rfl
  have hBridge37 : (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) = N3.frac (4826690295487374951025) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G037082F02LogY ^ 2) = (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogY) := pow_two q11EdgeS002G037082F02LogY
  have hBridge39 : (q11EdgeS002G037082F02LogY ^ 2) = N3.frac (4826690295487374951025) (230670250074995244008049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 230670250074995244008049 - (4826690295487374951025 : Int) * 1) * (230670250074995244008049 : Int) = (225843559779507869057024 : Int) * 1 * 230670250074995244008049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2)) = N3.frac (225843559779507869057024) (230670250074995244008049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (72351128917512447111614292793813560144591584026855313187739447925999937412848103827312948167861336682690904061044508887531478012947594879569796814353593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230670250074995244008049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (70837208107610968913274103467522287759450786207552060096043186142828375775867580597923627220723685507715034533859168990723614840504895609450842887815168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225843559779507869057024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375 : Int) * 230670250074995244008049 * (70837208107610968913274103467522287759450786207552060096043186142828375775867580597923627220723685507715034533859168990723614840504895609450842887815168 : Int) = (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375 : Int) * 72351128917512447111614292793813560144591584026855313187739447925999937412848103827312948167861336682690904061044508887531478012947594879569796814353593 * (225843559779507869057024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))) = N3.frac (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375) (70837208107610968913274103467522287759450786207552060096043186142828375775867580597923627220723685507715034533859168990723614840504895609450842887815168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (70837208107610968913274103467522287759450786207552060096043186142828375775867580597923627220723685507715034533859168990723614840504895609450842887815168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375 : Int) * (35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 : Int) = (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375 : Int) * 1 * 70837208107610968913274103467522287759450786207552060096043186142828375775867580597923627220723685507715034533859168990723614840504895609450842887815168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2)))) = N3.frac (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375) (35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G037082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G037082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G037082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G037082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((821614084197 : Int) * 274877906944 - (205403521049 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G037082F02LogUp - q11EdgeS002G037082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821614084196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (205403521049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (821614084196 : Int) = (1 : Int) * 1099511627776 * (205403521049 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G037082F02LogUp - q11EdgeS002G037082F02LogDown) / q11EdgeS002G037082F02LogDown) = N3.frac (1) (821614084196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2345519726071577432781103047844979016135469408688801358040189605087305830541053954567031485092654330815393423488811809081289431640 : Int) * 35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 - (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375 : Int) * 8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263) * (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) = (-794580786771233144345708856803063456490900686847075028546521129115293363941825565655777492243939375695819776201314105959281521232366184649352342937805915 : Int) * 8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 * 35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) = N3.frac (-794580786771233144345708856803063456490900686847075028546521129115293363941825565655777492243939375695819776201314105959281521232366184649352342937805915) (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G037082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-794580786771233144345708856803063456490900686847075028546521129115293363941825565655777492243939375695819776201314105959281521232366184649352342937805915 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968) * (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 : Int) = (825623211464455647520100604669463620001837916330017569369542462133214148175921031511441967289151524004296010513404389455788992952140578244031911071367184744725840328853 : Int) * 2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) + ((q11EdgeS002G037082F02LogK : Rat) * L2.lo)) = N3.frac (825623211464455647520100604669463620001837916330017569369542462133214148175921031511441967289151524004296010513404389455788992952140578244031911071367184744725840328853) (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2345519726071577432781103047844979016135469408688801358040189605087305830541053954567031485092654330815393423488811809081289431640 : Int) * 35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 + (878458634399383272255667880927792826357606611481384979828366832700001768245032870485126499936182721068507814829458221770698813803880615234375 : Int) * 8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263) * (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) = (-794580786635950514648203832875690602828020591588003610378387842221724871706025293346042430189229894705647637156763902475544955079678567323554728191712165 : Int) * 8050506332216962478220802903337209341526713213371829775218894556452608800069634516017457086716338080695225149295437201786725108263 * 35418604053805484456637051733761143879725393103776030048021593071414187887933790298961813610361842753857517266929584495361807420252447804725421443907584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) = N3.frac (-794580786635950514648203832875690602828020591588003610378387842221724871706025293346042430189229894705647637156763902475544955079678567323554728191712165) (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821614084196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-794580786635950514648203832875690602828020591588003610378387842221724871706025293346042430189229894705647637156763902475544955079678567323554728191712165 : Int) * 821614084196 + (1 : Int) * 2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968) * (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) = (-794580786632631155152545007433730526597297855903354369294054746659589430103346600811305065443408989135804746780559223983425215538203776561289290332494757 : Int) * 2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 * 821614084196 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) + ((q11EdgeS002G037082F02LogUp - q11EdgeS002G037082F02LogDown) / q11EdgeS002G037082F02LogDown)) = N3.frac (-794580786632631155152545007433730526597297855903354369294054746659589430103346600811305065443408989135804746780559223983425215538203776561289290332494757) (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G037082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-794580786632631155152545007433730526597297855903354369294054746659589430103346600811305065443408989135804746780559223983425215538203776561289290332494757 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968) * (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 : Int) = (825623211477673763251034748873607911060321812190805790695050642637122086695109652858580075460365140930977083479097309323885482843376911911670436887531997825019427751787 : Int) * 2727232512143022303161052983499608078738855268990754313697662666498892467370901853020059647997861892047028829553578006142859171359438480963857451180883968 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) + ((q11EdgeS002G037082F02LogUp - q11EdgeS002G037082F02LogDown) / q11EdgeS002G037082F02LogDown)) + ((q11EdgeS002G037082F02LogK : Rat) * L2.hi)) = N3.frac (825623211477673763251034748873607911060321812190805790695050642637122086695109652858580075460365140930977083479097309323885482843376911911670436887531997825019427751787) (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490273568394 : Int) * 260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 ≤ (825623211464455647520100604669463620001837916330017569369542462133214148175921031511441967289151524004296010513404389455788992952140578244031911071367184744725840328853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172860964389814634661351868825378707553473515167667815617672580952420244359598918174883674717337256409124841143012286326813183828939345409495962364823730826629169020928 rfl
  have hInt115 : (825623211464455647520100604669463620001837916330017569369542462133214148175921031511441967289151524004296010513404389455788992952140578244031911071367184744725840328853 : Int) * 1099511627776 < ((3490273568394 : Int)+1) * 260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87228195780075035058444596428413871977133257158873542729043600468754040324668302610263004969958837726829904107077168909894424523668236774709803471976269173370830979071 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) + ((q11EdgeS002G037082F02LogK : Rat) * L2.lo))) = N3.frac (3490273568394) 1099511627776 := root129_rdn_cert (3490273568394 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490273568451 : Int)-1) * 260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 < (825623211477673763251034748873607911060321812190805790695050642637122086695109652858580075460365140930977083479097309323885482843376911911670436887531997825019427751787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141339938326946061308955321504144606416820184898607644457411831848272370209757828618920064700368966514909235067105604016377544102422437194345638912402626191352462835711 rfl
  have hInt119 : (825623211477673763251034748873607911060321812190805790695050642637122086695109652858580075460365140930977083479097309323885482843376911911670436887531997825019427751787 : Int) * 1099511627776 ≤ (3490273568451 : Int) * 260089160169889669719796465253792579530606772326541358346716181421174284684267220785146679687296094135954745250089455236707608352607582184205765836800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118749221842943608410841143749647973113786587427933713889304349572901914474509392166226614986927127621045510182983851220330064250185144989860126924397373808647537164288 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) + ((q11EdgeS002G037082F02LogUp - q11EdgeS002G037082F02LogDown) / q11EdgeS002G037082F02LogDown)) + ((q11EdgeS002G037082F02LogK : Rat) * L2.hi))) = N3.frac (3490273568451) 1099511627776 := root129_rup_cert (3490273568451 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G037082F02LogPositive.lo = N3.frac (1745136784197) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G037082F02LogPositive.hi = N3.frac (3490273568451) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490273568394 : Int) * 549755813888 = (1745136784197 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) + ((q11EdgeS002G037082F02LogK : Rat) * L2.lo))) = q11EdgeS002G037082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490273568451 : Int) * 1099511627776 = (3490273568451 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G037082F02LogY * q11EdgeS002G037082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G037082F02LogY) * q11EdgeS002G037082F02LogP6) / ((1 : Rat) - (q11EdgeS002G037082F02LogY ^ 2))))) + ((q11EdgeS002G037082F02LogUp - q11EdgeS002G037082F02LogDown) / q11EdgeS002G037082F02LogDown)) + ((q11EdgeS002G037082F02LogK : Rat) * L2.hi))) = q11EdgeS002G037082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G037082F02LogValue : QI := ⟨((1745136784197 : Rat) / 549755813888), ((3490273568451 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G037082F02LogValue_exact : logI q11EdgeS002G037082F02LogArgument = q11EdgeS002G037082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G037082F02LogArgument q11EdgeS002G037082F02LogK q11EdgeS002G037082F02LogPositive q11EdgeS002G037082F02LogValue q11EdgeS002G037082F02LogK_exact q11EdgeS002G037082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F02LogArgument = N3.frac (607606155899042085857799574033007546668588601) (25409969168068750907205373797403740025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25409969168068750907205373797403740025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25409969168068750907205373797403740024999999 rfl
  have hInt7 : (0 : Int) * 25409969168068750907205373797403740025000000 < (607606155899042085857799574033007546668588601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 607606155899042085857799574033007546668588600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G037082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F02LogPositive.lo = N3.frac (1745136784197) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G037082F02LogPositive.hi = N3.frac (3490273568451) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G037082F02LogValue.lo = N3.frac (1745136784197) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G037082F02LogValue.hi = N3.frac (3490273568451) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745136784197 : Int) * 549755813888 = (1745136784197 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G037082F02LogPositive.lo = q11EdgeS002G037082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3490273568451 : Int) * 1099511627776 = (3490273568451 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G037082F02LogPositive.hi = q11EdgeS002G037082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G037082F02AtanMagnitude : Rat := ((24627942818605772356949 : Rat) / 1034692428950000000000)
def q11EdgeS002G037082F02AtanReduced : Rat := ((1034692428950000000000 : Rat) / 24627942818605772356949)
def q11EdgeS002G037082F02AtanRatio : Rat := ((1034692428950000000000 : Rat) / 24627942818605772356949)
def q11EdgeS002G037082F02AtanDown : Rat := ((5774215315 : Rat) / 137438953472)
def q11EdgeS002G037082F02AtanUp : Rat := ((46193722521 : Rat) / 1099511627776)
def q11EdgeS002G037082F02AtanIndex : Nat := 0
theorem q11EdgeS002G037082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G037082F02AtanArgument = q11EdgeS002G037082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G037082F02AtanArgument = N3.frac (24627942818605772356949) (1034692428950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (0 : Int) * 1034692428950000000000 ≤ (24627942818605772356949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24627942818605772356949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G037082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G037082F02AtanMagnitude = N3.frac (24627942818605772356949) (1034692428950000000000) := rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24627942818605772356949 : Int) * 1034692428950000000000 = (24627942818605772356949 : Int) * 1034692428950000000000 := rfl
  have hBridge11 : q11EdgeS002G037082F02AtanArgument = q11EdgeS002G037082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G037082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G037082F02AtanMagnitude = q11EdgeS002G037082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G037082F02AtanMagnitude = N3.frac (24627942818605772356949) (1034692428950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt5 : (1 : Int) * 1034692428950000000000 < (24627942818605772356949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23593250389655772356948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1034692428950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1034692428950000000000 * (24627942818605772356949 : Int) = (1034692428950000000000 : Int) * 1 * (24627942818605772356949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G037082F02AtanMagnitude) = N3.frac (1034692428950000000000) (24627942818605772356949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G037082F02AtanReduced = N3.frac (1034692428950000000000) (24627942818605772356949) := rfl
  have hInt14 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1034692428950000000000 : Int) * 24627942818605772356949 = (1034692428950000000000 : Int) * 24627942818605772356949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G037082F02AtanMagnitude) = q11EdgeS002G037082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G037082F02AtanIndex_exact : atIdx q11EdgeS002G037082F02AtanReduced = q11EdgeS002G037082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G037082F02AtanReduced = N3.frac (1034692428950000000000) (24627942818605772356949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24627942818605772356949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24627942818605772356948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1034692428950000000000 : Int) * 8 < (1 : Int) * 24627942818605772356949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16350403387005772356948 rfl
  have hBridge13 : q11EdgeS002G037082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G037082F02AtanIndex]
theorem q11EdgeS002G037082F02AtanRatio_exact : (q11EdgeS002G037082F02AtanReduced - (q11EdgeS002G037082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G037082F02AtanReduced * ((q11EdgeS002G037082F02AtanIndex : Rat) / 4)) = q11EdgeS002G037082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G037082F02AtanReduced = N3.frac (1034692428950000000000) (24627942818605772356949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G037082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G037082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G037082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1034692428950000000000 : Int) * 1 - (0 : Int) * 24627942818605772356949) * (24627942818605772356949 : Int) = (1034692428950000000000 : Int) * 24627942818605772356949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G037082F02AtanReduced - ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1034692428950000000000) (24627942818605772356949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1034692428950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24627942818605772356949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G037082F02AtanReduced * ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G037082F02AtanReduced * ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1034692428950000000000 : Int) * 1 * (24627942818605772356949 : Int) = (1034692428950000000000 : Int) * 24627942818605772356949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F02AtanReduced - ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F02AtanReduced * ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1034692428950000000000) (24627942818605772356949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G037082F02AtanRatio = N3.frac (1034692428950000000000) (24627942818605772356949) := rfl
  have hInt35 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24627942818605772356949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1034692428950000000000 : Int) * 24627942818605772356949 = (1034692428950000000000 : Int) * 24627942818605772356949 := rfl
  have hBridge38 : ((q11EdgeS002G037082F02AtanReduced - ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G037082F02AtanReduced * ((q11EdgeS002G037082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G037082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G037082F02AtanDown_exact : rdn q11EdgeS002G037082F02AtanRatio = q11EdgeS002G037082F02AtanDown := by
  have hBridge1 : q11EdgeS002G037082F02AtanRatio = N3.frac (1034692428950000000000) (24627942818605772356949) := rfl
  have hInt2 : 0 < (24627942818605772356949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46193722520 : Int) * 24627942818605772356949 ≤ (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1215984988011500208520 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 < ((46193722520 : Int)+1) * 24627942818605772356949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23411957830594272148428 rfl
  have hBridge5 : (rdn q11EdgeS002G037082F02AtanRatio) = N3.frac (46193722520) 1099511627776 := root129_rdn_cert (46193722520 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46193722520 : Int) * 137438953472 = (5774215315 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G037082F02AtanRatio) = q11EdgeS002G037082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G037082F02AtanUp_exact : rup q11EdgeS002G037082F02AtanRatio = q11EdgeS002G037082F02AtanUp := by
  have hBridge1 : q11EdgeS002G037082F02AtanRatio = N3.frac (1034692428950000000000) (24627942818605772356949) := rfl
  have hInt2 : 0 < (24627942818605772356949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46193722521 : Int)-1) * 24627942818605772356949 < (1034692428950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1215984988011500208519 rfl
  have hInt4 : (1034692428950000000000 : Int) * 1099511627776 ≤ (46193722521 : Int) * 24627942818605772356949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23411957830594272148429 rfl
  have hBridge5 : (rup q11EdgeS002G037082F02AtanRatio) = N3.frac (46193722521) 1099511627776 := root129_rup_cert (46193722521 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G037082F02AtanUp = N3.frac (46193722521) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46193722521 : Int) * 1099511627776 = (46193722521 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G037082F02AtanRatio) = q11EdgeS002G037082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G037082F02AtanH0 : Rat := ((151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987 : Rat) / (63 * 2 ^ 370))
def q11EdgeS002G037082F02AtanH1 : Rat := ((2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741 : Rat) / (63 * 2 ^ 296))
def q11EdgeS002G037082F02AtanH2 : Rat := ((424084543882577568130358670004413263027811139303273802079752003937527 : Rat) / (315 * 2 ^ 222))
def q11EdgeS002G037082F02AtanH3 : Rat := ((3206905045204059759857622544991077453642741229 : Rat) / (63 * 2 ^ 148))
def q11EdgeS002G037082F02AtanH4 : Rat := ((18862186471248051314509 : Rat) / (9 * 2 ^ 74))
def q11EdgeS002G037082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G037082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G037082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G037082F02AtanP1 : Rat := ((33341562503980549225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS002G037082F02AtanP2 : Rat := ((1111659790206841711555172897132648100625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS002G037082F02AtanP3 : Rat := ((37064474378343317369795275712682874457917093681640565765625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS002G037082F02AtanP4 : Rat := ((1235787489162719327304111646119415724565077537399008208378653039849420125390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS002G037082F02AtanP5 : Rat := ((41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS002G037082F02AtanP6 : Rat := ((1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS002G037082F02AtanH6_exact : hsum (-q11EdgeS002G037082F02AtanDown ^ 2) 6 0 = q11EdgeS002G037082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge8 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (-33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G037082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G037082F02AtanH5_exact : hsum (-q11EdgeS002G037082F02AtanDown ^ 2) 5 1 = q11EdgeS002G037082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge8 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (-33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33341562503980549225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH6)) = q11EdgeS002G037082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F02AtanDown ^ 2) 5 0 q11EdgeS002G037082F02AtanH6 q11EdgeS002G037082F02AtanH5 q11EdgeS002G037082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb7c2cdf5c6812e7 : q11EdgeS002G037082F02AtanH4 = N3.frac (18862186471248051314509) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanH4_exact : hsum (-q11EdgeS002G037082F02AtanDown ^ 2) 4 2 = q11EdgeS002G037082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge8 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (-33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F02AtanH4 = N3.frac (18862186471248051314509) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bb7c2cdf5c6812e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-33341562503980549225 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-3031051136725504475 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH5) = N3.frac (-3031051136725504475) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-3031051136725504475 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18862186471248051314509 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH5)) = N3.frac (18862186471248051314509) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18862186471248051314509 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18862186471248051314509 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH5)) = q11EdgeS002G037082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F02AtanDown ^ 2) 4 1 q11EdgeS002G037082F02AtanH5 q11EdgeS002G037082F02AtanH4 q11EdgeS002G037082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3882d4032b97a43b : q11EdgeS002G037082F02AtanH3 = N3.frac (3206905045204059759857622544991077453642741229) (((63 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanH3_exact : hsum (-q11EdgeS002G037082F02AtanDown ^ 2) 3 3 = q11EdgeS002G037082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge8 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (-33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F02AtanH3 = N3.frac (3206905045204059759857622544991077453642741229) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3882d4032b97a43b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F02AtanH4 = N3.frac (18862186471248051314509) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bb7c2cdf5c6812e7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-33341562503980549225 : Int) * (18862186471248051314509 : Int) * (((9 * 2 ^ 148 : Nat) : Int) : Int) = (-628894769192853217645840895755229031205525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH4) = N3.frac (-628894769192853217645840895755229031205525) (((9 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 148 : Nat) : Int) + (-628894769192853217645840895755229031205525 : Int) * 7) * (((63 * 2 ^ 148 : Nat) : Int) : Int) = (3206905045204059759857622544991077453642741229 : Int) * 7 * ((9 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH4)) = N3.frac (3206905045204059759857622544991077453642741229) (((63 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (3206905045204059759857622544991077453642741229 : Int) * ((63 * 2 ^ 148 : Nat) : Int) = (3206905045204059759857622544991077453642741229 : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH4)) = q11EdgeS002G037082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F02AtanDown ^ 2) 3 2 q11EdgeS002G037082F02AtanH4 q11EdgeS002G037082F02AtanH3 q11EdgeS002G037082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d0aff7ae8d52a509 : q11EdgeS002G037082F02AtanH2 = N3.frac (424084543882577568130358670004413263027811139303273802079752003937527) (((315 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanH2_exact : hsum (-q11EdgeS002G037082F02AtanDown ^ 2) 2 4 = q11EdgeS002G037082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge8 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (-33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F02AtanH2 = N3.frac (424084543882577568130358670004413263027811139303273802079752003937527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d0aff7ae8d52a509
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F02AtanH3 = N3.frac (3206905045204059759857622544991077453642741229) (((63 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_3882d4032b97a43b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-33341562503980549225 : Int) * (3206905045204059759857622544991077453642741229 : Int) * (((63 * 2 ^ 222 : Nat) : Int) : Int) = (-106923225009001727129363523229184016394777070348042899525971497525 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH3) = N3.frac (-106923225009001727129363523229184016394777070348042899525971497525) (((63 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 222 : Nat) : Int) + (-106923225009001727129363523229184016394777070348042899525971497525 : Int) * 5) * (((315 * 2 ^ 222 : Nat) : Int) : Int) = (424084543882577568130358670004413263027811139303273802079752003937527 : Int) * 5 * ((63 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH3)) = N3.frac (424084543882577568130358670004413263027811139303273802079752003937527) (((315 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (424084543882577568130358670004413263027811139303273802079752003937527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) = (424084543882577568130358670004413263027811139303273802079752003937527 : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH3)) = q11EdgeS002G037082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F02AtanDown ^ 2) 2 3 q11EdgeS002G037082F02AtanH3 q11EdgeS002G037082F02AtanH2 q11EdgeS002G037082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc660c25709d36f5 : q11EdgeS002G037082F02AtanH1 = N3.frac (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741) (((63 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanH1_exact : hsum (-q11EdgeS002G037082F02AtanDown ^ 2) 1 5 = q11EdgeS002G037082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge8 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (-33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F02AtanH1 = N3.frac (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fc660c25709d36f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F02AtanH2 = N3.frac (424084543882577568130358670004413263027811139303273802079752003937527) (((315 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_d0aff7ae8d52a509
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-33341562503980549225 : Int) * (424084543882577568130358670004413263027811139303273802079752003937527 : Int) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (-2827928265366608410280526874638540797585760460000276942130938999322932558680644009653315 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((315 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH2) = N3.frac (-2827928265366608410280526874638540797585760460000276942130938999322932558680644009653315) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 296 : Nat) : Int) + (-2827928265366608410280526874638540797585760460000276942130938999322932558680644009653315 : Int) * 3) * (((63 * 2 ^ 296 : Nat) : Int) : Int) = (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741 : Int) * 3 * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH2)) = N3.frac (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741) (((63 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741 : Int) * ((63 * 2 ^ 296 : Nat) : Int) = (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741 : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH2)) = q11EdgeS002G037082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F02AtanDown ^ 2) 1 4 q11EdgeS002G037082F02AtanH2 q11EdgeS002G037082F02AtanH1 q11EdgeS002G037082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6649c859f1c97cf3 : q11EdgeS002G037082F02AtanH0 = N3.frac (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987) (((63 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanH0_exact : hsum (-q11EdgeS002G037082F02AtanDown ^ 2) 0 6 = q11EdgeS002G037082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge8 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (-33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G037082F02AtanH0 = N3.frac (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6649c859f1c97cf3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G037082F02AtanH1 = N3.frac (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741) (((63 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_fc660c25709d36f5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-33341562503980549225 : Int) * (2670781790673646379817054439162670295582466506226541052017803400778302523380698782856055741 : Int) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (-89048038008238476262579154474349451016648057815520165619615858858802474240375716268527695912091428466394350725 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((63 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH1) = N3.frac (-89048038008238476262579154474349451016648057815520165619615858858802474240375716268527695912091428466394350725) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 370 : Nat) : Int) + (-89048038008238476262579154474349451016648057815520165619615858858802474240375716268527695912091428466394350725 : Int) * 1) * (((63 * 2 ^ 370 : Nat) : Int) : Int) = (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987 : Int) * 1 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH1)) = N3.frac (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987) (((63 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987 : Int) * ((63 * 2 ^ 370 : Nat) : Int) = (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987 : Int) * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G037082F02AtanDown ^ 2)) * q11EdgeS002G037082F02AtanH1)) = q11EdgeS002G037082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G037082F02AtanDown ^ 2) 0 5 q11EdgeS002G037082F02AtanH1 q11EdgeS002G037082F02AtanH0 q11EdgeS002G037082F02AtanH1_exact hBridge33
theorem q11EdgeS002G037082F02AtanP0_exact : (q11EdgeS002G037082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G037082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G037082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2358d409067ddf3a : q11EdgeS002G037082F02AtanP1 = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanP1_exact : (q11EdgeS002G037082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G037082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G037082F02AtanP1 = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2358d409067ddf3a
  have hBridge2 : q11EdgeS002G037082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge10 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33341562503980549225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02AtanP0 * (q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33341562503980549225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (33341562503980549225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F02AtanP0 * (q11EdgeS002G037082F02AtanDown ^ 2)) = q11EdgeS002G037082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02AtanDown ^ 2) 0 q11EdgeS002G037082F02AtanP0 q11EdgeS002G037082F02AtanP1 q11EdgeS002G037082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_12c7d3eae1fb99c9 : q11EdgeS002G037082F02AtanP2 = N3.frac (1111659790206841711555172897132648100625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanP2_exact : (q11EdgeS002G037082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G037082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G037082F02AtanP2 = N3.frac (1111659790206841711555172897132648100625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_12c7d3eae1fb99c9
  have hBridge2 : q11EdgeS002G037082F02AtanP1 = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2358d409067ddf3a
  have hBridge3 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge10 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33341562503980549225 : Int) * (33341562503980549225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (1111659790206841711555172897132648100625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02AtanP1 * (q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (1111659790206841711555172897132648100625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1111659790206841711555172897132648100625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (1111659790206841711555172897132648100625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F02AtanP1 * (q11EdgeS002G037082F02AtanDown ^ 2)) = q11EdgeS002G037082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02AtanDown ^ 2) 1 q11EdgeS002G037082F02AtanP1 q11EdgeS002G037082F02AtanP2 q11EdgeS002G037082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5e4780d62ef5e23c : q11EdgeS002G037082F02AtanP3 = N3.frac (37064474378343317369795275712682874457917093681640565765625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanP3_exact : (q11EdgeS002G037082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G037082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G037082F02AtanP3 = N3.frac (37064474378343317369795275712682874457917093681640565765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5e4780d62ef5e23c
  have hBridge2 : q11EdgeS002G037082F02AtanP2 = N3.frac (1111659790206841711555172897132648100625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_12c7d3eae1fb99c9
  have hBridge3 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge10 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1111659790206841711555172897132648100625 : Int) * (33341562503980549225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (37064474378343317369795275712682874457917093681640565765625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02AtanP2 * (q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (37064474378343317369795275712682874457917093681640565765625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37064474378343317369795275712682874457917093681640565765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (37064474378343317369795275712682874457917093681640565765625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F02AtanP2 * (q11EdgeS002G037082F02AtanDown ^ 2)) = q11EdgeS002G037082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02AtanDown ^ 2) 2 q11EdgeS002G037082F02AtanP2 q11EdgeS002G037082F02AtanP3 q11EdgeS002G037082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ee8bdea4fb5861fb : q11EdgeS002G037082F02AtanP4 = N3.frac (1235787489162719327304111646119415724565077537399008208378653039849420125390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanP4_exact : (q11EdgeS002G037082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G037082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G037082F02AtanP4 = N3.frac (1235787489162719327304111646119415724565077537399008208378653039849420125390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ee8bdea4fb5861fb
  have hBridge2 : q11EdgeS002G037082F02AtanP3 = N3.frac (37064474378343317369795275712682874457917093681640565765625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_5e4780d62ef5e23c
  have hBridge3 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge10 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37064474378343317369795275712682874457917093681640565765625 : Int) * (33341562503980549225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (1235787489162719327304111646119415724565077537399008208378653039849420125390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02AtanP3 * (q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (1235787489162719327304111646119415724565077537399008208378653039849420125390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1235787489162719327304111646119415724565077537399008208378653039849420125390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (1235787489162719327304111646119415724565077537399008208378653039849420125390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F02AtanP3 * (q11EdgeS002G037082F02AtanDown ^ 2)) = q11EdgeS002G037082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02AtanDown ^ 2) 3 q11EdgeS002G037082F02AtanP3 q11EdgeS002G037082F02AtanP4 q11EdgeS002G037082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_11c42f9c4336d333 : q11EdgeS002G037082F02AtanP5 = N3.frac (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanP5_exact : (q11EdgeS002G037082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G037082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G037082F02AtanP5 = N3.frac (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_11c42f9c4336d333
  have hBridge2 : q11EdgeS002G037082F02AtanP4 = N3.frac (1235787489162719327304111646119415724565077537399008208378653039849420125390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_ee8bdea4fb5861fb
  have hBridge3 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge10 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1235787489162719327304111646119415724565077537399008208378653039849420125390625 : Int) * (33341562503980549225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02AtanP4 * (q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F02AtanP4 * (q11EdgeS002G037082F02AtanDown ^ 2)) = q11EdgeS002G037082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02AtanDown ^ 2) 4 q11EdgeS002G037082F02AtanP4 q11EdgeS002G037082F02AtanP5 q11EdgeS002G037082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f32db4962de6d07b : q11EdgeS002G037082F02AtanP6 = N3.frac (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanP6_exact : (q11EdgeS002G037082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G037082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G037082F02AtanP6 = N3.frac (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f32db4962de6d07b
  have hBridge2 : q11EdgeS002G037082F02AtanP5 = N3.frac (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_11c42f9c4336d333
  have hBridge3 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5774215315 : Int) * (5774215315 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (33341562503980549225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G037082F02AtanDown ^ 2) = (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanDown) := pow_two q11EdgeS002G037082F02AtanDown
  have hBridge10 : (q11EdgeS002G037082F02AtanDown ^ 2) = N3.frac (33341562503980549225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41203085811555992053519353273261284796343432550405452471228414633584717563785863748385555166015625 : Int) * (33341562503980549225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G037082F02AtanP5 * (q11EdgeS002G037082F02AtanDown ^ 2)) = N3.frac (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G037082F02AtanP5 * (q11EdgeS002G037082F02AtanDown ^ 2)) = q11EdgeS002G037082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G037082F02AtanDown ^ 2) 5 q11EdgeS002G037082F02AtanP5 q11EdgeS002G037082F02AtanP6 q11EdgeS002G037082F02AtanP5_exact hBridge19
def q11EdgeS002G037082F02AtanSeries : QI := ⟨((214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Rat) / (819 * 2 ^ 481)), ((214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Rat) / (819 * 2 ^ 481))⟩
def q11EdgeS002G037082F02AtanShifted : QI := ⟨((214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Rat) / (819 * 2 ^ 481)), ((214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Rat) / (819 * 2 ^ 481))⟩
def q11EdgeS002G037082F02AtanPositive : QI := ⟨((745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899 : Rat) / (78105926513671875 * 2 ^ 481)), ((745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493 : Rat) / (78105926513671875 * 2 ^ 481))⟩
def q11EdgeS002G037082F02AtanValue : QI := ⟨((840471126783 : Rat) / 549755813888), ((3283090339 : Rat) / 2147483648)⟩
private theorem root158SharedFracBridge_b5063098f5c86452 : q11EdgeS002G037082F02AtanSeries.lo = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa8fdb08ebe5113e : q11EdgeS002G037082F02AtanSeries.hi = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanSeries_exact : atser q11EdgeS002G037082F02AtanRatio = q11EdgeS002G037082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G037082F02AtanRatio q11EdgeS002G037082F02AtanDown q11EdgeS002G037082F02AtanUp q11EdgeS002G037082F02AtanH0 q11EdgeS002G037082F02AtanP6 q11EdgeS002G037082F02AtanSeries
    q11EdgeS002G037082F02AtanDown_exact q11EdgeS002G037082F02AtanUp_exact q11EdgeS002G037082F02AtanH0_exact q11EdgeS002G037082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F02AtanDown = N3.frac (5774215315) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G037082F02AtanUp = N3.frac (46193722521) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G037082F02AtanH0 = N3.frac (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987) (((63 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_6649c859f1c97cf3
  have hBridge7 : q11EdgeS002G037082F02AtanP6 = N3.frac (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f32db4962de6d07b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (5774215315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5774215315 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G037082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (5774215315 : Int) * (151420131061897290721343593105599360859043384537358011333449139296627066153953244188461622087886107141529794820987 : Int) * (((63 * 2 ^ 407 : Nat) : Int) : Int) = (874332439776914549040189572687480241726499867245046818679545591900152333229674970386949844549614235832352213784150818815905 : Int) * 137438953472 * ((63 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanH0) = N3.frac (874332439776914549040189572687480241726499867245046818679545591900152333229674970386949844549614235832352213784150818815905) (((63 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5774215315 : Int) * (1373775260942868242596716562332763326061965748262466927182597835551702060365508419253652969674499553531340742431640625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (7932474151104431146429096142935994123617341262622571170618746223528489511279573212215883847189725886961330047432249637451171875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanP6) = N3.frac (7932474151104431146429096142935994123617341262622571170618746223528489511279573212215883847189725886961330047432249637451171875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7932474151104431146429096142935994123617341262622571170618746223528489511279573212215883847189725886961330047432249637451171875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (7932474151104431146429096142935994123617341262622571170618746223528489511279573212215883847189725886961330047432249637451171875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanP6) / (13 : Rat)) = N3.frac (7932474151104431146429096142935994123617341262622571170618746223528489511279573212215883847189725886961330047432249637451171875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((874332439776914549040189572687480241726499867245046818679545591900152333229674970386949844549614235832352213784150818815905 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (7932474151104431146429096142935994123617341262622571170618746223528489511279573212215883847189725886961330047432249637451171875 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanH0) - ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanP6) / (13 : Rat))) = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((874332439776914549040189572687480241726499867245046818679545591900152333229674970386949844549614235832352213784150818815905 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (7932474151104431146429096142935994123617341262622571170618746223528489511279573212215883847189725886961330047432249637451171875 : Int) * ((63 * 2 ^ 407 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (214703746841383480449973044972327179559362101137932511272544002172849863666385934944974546005136598749882471739505949210342336227681303392672841885 : Int) * ((63 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanH0) + ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanP6) / (13 : Rat))) = N3.frac (214703746841383480449973044972327179559362101137932511272544002172849863666385934944974546005136598749882471739505949210342336227681303392672841885) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46193722521 : Int) * 137438953472 - (5774215315 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS002G037082F02AtanUp - q11EdgeS002G037082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((214703746841383480449973044972327179559362101137932511272544002172849863666385934944974546005136598749882471739505949210342336227681303392672841885 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 481 : Nat) : Int)) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * ((819 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanH0) + ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F02AtanUp - q11EdgeS002G037082F02AtanDown)) = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G037082F02AtanSeries.lo = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b5063098f5c86452
  have hBridge52 : q11EdgeS002G037082F02AtanSeries.hi = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fa8fdb08ebe5113e
  have hInt53 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanH0) - ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanP6) / (13 : Rat))) = q11EdgeS002G037082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanH0) + ((q11EdgeS002G037082F02AtanDown * q11EdgeS002G037082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G037082F02AtanUp - q11EdgeS002G037082F02AtanDown)) = q11EdgeS002G037082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_29672b45787db10e : q11EdgeS002G037082F02AtanShifted.lo = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_498d2e999a311490 : q11EdgeS002G037082F02AtanShifted.hi = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanShifted_exact : atanS q11EdgeS002G037082F02AtanReduced = q11EdgeS002G037082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G037082F02AtanReduced q11EdgeS002G037082F02AtanRatio q11EdgeS002G037082F02AtanIndex q11EdgeS002G037082F02AtanSeries q11EdgeS002G037082F02AtanShifted
    q11EdgeS002G037082F02AtanIndex_exact q11EdgeS002G037082F02AtanRatio_exact q11EdgeS002G037082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F02AtanSeries.lo = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b5063098f5c86452
  have hBridge5 : q11EdgeS002G037082F02AtanSeries.hi = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_fa8fdb08ebe5113e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * 1) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * 1 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G037082F02AtanSeries.lo) = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 481 : Nat) : Int) + (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * 1) * (((819 * 2 ^ 481 : Nat) : Int) : Int) = (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * 1 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G037082F02AtanSeries.hi) = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G037082F02AtanShifted.lo = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_29672b45787db10e
  have hBridge17 : q11EdgeS002G037082F02AtanShifted.hi = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_498d2e999a311490
  have hInt18 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G037082F02AtanSeries.lo) = q11EdgeS002G037082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * ((819 * 2 ^ 481 : Nat) : Int) = (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G037082F02AtanSeries.hi) = q11EdgeS002G037082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G037082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8b387a3c8411e629 : q11EdgeS002G037082F02AtanPositive.lo = N3.frac (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ca40b8f89b4c39f : q11EdgeS002G037082F02AtanPositive.hi = N3.frac (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS002G037082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G037082F02AtanPositive_exact : atanP q11EdgeS002G037082F02AtanMagnitude = q11EdgeS002G037082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G037082F02AtanMagnitude q11EdgeS002G037082F02AtanReduced q11EdgeS002G037082F02AtanShifted q11EdgeS002G037082F02AtanPositive
    q11EdgeS002G037082F02AtanReduced_exact q11EdgeS002G037082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F02AtanMagnitude = N3.frac (24627942818605772356949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (1 : Int) * 1034692428950000000000 < (24627942818605772356949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23593250389655772356948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G037082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G037082F02AtanShifted.lo = N3.frac (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_29672b45787db10e
  have hBridge24 : q11EdgeS002G037082F02AtanShifted.hi = N3.frac (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973) (((819 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_498d2e999a311490
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 481 : Nat) : Int) - (214703746846034112599958217186076368611395505150710888416316763824182211112705806640012615530169024300933818303523640657182429975552903695280930973 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899 : Int) * 100000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F02AtanShifted.hi) = N3.frac (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 481 : Nat) : Int) - (214703746841383479450481301933168855109295987127997251696759003082405896168423910780384867583910374010681106993600487453214750251217849073825185635 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) = (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493 : Int) * 200000000000000000000 * ((819 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F02AtanShifted.lo) = N3.frac (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G037082F02AtanPositive.lo = N3.frac (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b387a3c8411e629
  have hBridge46 : q11EdgeS002G037082F02AtanPositive.hi = N3.frac (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1ca40b8f89b4c39f
  have hInt47 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G037082F02AtanShifted.hi) = q11EdgeS002G037082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) = (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G037082F02AtanShifted.lo) = q11EdgeS002G037082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G037082F02AtanValue_exact : atanI q11EdgeS002G037082F02AtanArgument = q11EdgeS002G037082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G037082F02AtanArgument q11EdgeS002G037082F02AtanMagnitude q11EdgeS002G037082F02AtanPositive q11EdgeS002G037082F02AtanValue
    q11EdgeS002G037082F02AtanMagnitude_exact q11EdgeS002G037082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F02AtanArgument = N3.frac (24627942818605772356949) (1034692428950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1034692428950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034692428949999999999 rfl
  have hInt7 : (0 : Int) * 1034692428950000000000 ≤ (24627942818605772356949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24627942818605772356949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G037082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G037082F02AtanPositive.lo = N3.frac (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8b387a3c8411e629
  have hBridge10 : q11EdgeS002G037082F02AtanPositive.hi = N3.frac (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493) (((78105926513671875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1ca40b8f89b4c39f
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1680942253566 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) ≤ (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 184991523715290192032748931657746712928037782808341071209503454593060071969650649533410373104892667272969804347142808938360967496891330022685096126724353896218624 rfl
  have hInt13 : (745529564543183451758705920660150732729430208485607232810656435837201455206360266836099875937392605612724281357967238548782865615434187637645029063350035263398899 : Int) * 1099511627776 < ((1680942253566 : Int)+1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 302662602014995001887678034284751151682272176382525660921243300994170506279973229494629692357029010198171678309037005238460148393866632331183703873275646103781375 rfl
  have hBridge14 : (rdn q11EdgeS002G037082F02AtanPositive.lo) = N3.frac (1680942253566) 1099511627776 := root129_rdn_cert (1680942253566 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1680942253568 : Int)-1) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) < (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184991631200502494802537045053801631038028962967604027544910883494178447481262892810409816767571896868141855797900562524446973237440263133765233037400417991917567 rfl
  have hInt17 : (745529564543626970700112555551660312376219263292766625049620400254678340875097524923158853301664964575645234945882006047539909672347503874424190922749198610324493 : Int) * 1099511627776 ≤ (1680942253568 : Int) * ((78105926513671875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 302662494529782699117889920888696233572280996223262704585835872093052130768360986217630248694349780602999626858279251652374142653317699220103566962599582008082432 rfl
  have hBridge18 : (rup q11EdgeS002G037082F02AtanPositive.hi) = N3.frac (1680942253568) 1099511627776 := root129_rup_cert (1680942253568 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G037082F02AtanValue.lo = N3.frac (840471126783) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G037082F02AtanValue.hi = N3.frac (3283090339) (2147483648) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680942253566 : Int) * 549755813888 = (840471126783 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G037082F02AtanPositive.lo) = q11EdgeS002G037082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680942253568 : Int) * 2147483648 = (3283090339 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G037082F02AtanPositive.hi) = q11EdgeS002G037082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G037082F02 : EV := ⟨⟨((3499359616605 : Rat) / 1099511627776), ((1749679808373 : Rat) / 549755813888)⟩, ⟨((1745136784197 : Rat) / 1099511627776), ((3490273568451 : Rat) / 2199023255552)⟩, ⟨((840471126783 : Rat) / 549755813888), ((3283090339 : Rat) / 2147483648)⟩⟩
theorem q11EdgeS002G037082F02AtU_exact : edge q11EdgeS002G037082F02U q11EdgeS002G037082Y = q11EdgeS002G037082F02 := by
  refine q11Edge082_exact q11EdgeS002G037082F02U q11EdgeS002G037082Y q11EdgeS002G037082F02LogArgument q11EdgeS002G037082F02AtanArgument q11EdgeS002G037082F02LogValue q11EdgeS002G037082F02AtanValue q11EdgeS002G037082F02
    q11EdgeS002G037082F02LogArgument_exact q11EdgeS002G037082F02AtanArgument_exact q11EdgeS002G037082F02LogValue_exact q11EdgeS002G037082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G037082F02U = N3.frac (24627942818605772356949) (5040830206232774005000) := rfl
  have hBridge5 : q11EdgeS002G037082Y = N3.frac (206938485790000000) (1008166041246554801) := rfl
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
  have hInt17 : 0 < (5040830206232774005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5040830206232774004999 rfl
  have hInt18 : (0 : Int) * 5040830206232774005000 ≤ (24627942818605772356949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24627942818605772356949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G037082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008166041246554801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008166041246554800 rfl
  have hInt22 : (0 : Int) * 1008166041246554801 ≤ (206938485790000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206938485790000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G037082F02LogValue.lo = N3.frac (1745136784197) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G037082F02LogValue.hi = N3.frac (3490273568451) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1745136784197 : Int) * (1099511627776 : Int) = (1745136784197 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.lo) = N3.frac (1745136784197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3490273568451 : Int) * (2199023255552 : Int) = (3490273568451 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.hi) = N3.frac (3490273568451) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G037082F02AtanValue.lo = N3.frac (840471126783) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G037082F02AtanValue.hi = N3.frac (3283090339) (2147483648) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1745136784197 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645625156421 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.lo) - (1 : Rat)) = N3.frac (645625156421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24627942818605772356949 : Int) * (645625156421 : Int) * (5542451425397427126997488762880000 : Int) = (15900419434589795407088715971319529 : Int) * 5040830206232774005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.lo) - (1 : Rat))) = N3.frac (15900419434589795407088715971319529) (5542451425397427126997488762880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (206938485790000000 : Int) * (840471126783 : Int) * (4330040176091739942966788096 : Int) = (1358795486927258858699765625 : Int) * 1008166041246554801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.lo) = N3.frac (1358795486927258858699765625) (4330040176091739942966788096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5542451425397427126997488762880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330040176091739942966788096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (426342417338263625153652981760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15900419434589795407088715971319529 : Int) * 4330040176091739942966788096 + (1358795486927258858699765625 : Int) * 5542451425397427126997488762880000) * (426342417338263625153652981760000 : Int) = (1356898281373591288171108920870733 : Int) * 5542451425397427126997488762880000 * 4330040176091739942966788096 := rfl
  have hBridge57 : ((q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.lo)) = N3.frac (1356898281373591288171108920870733) (426342417338263625153652981760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3490273568451 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1291250312899 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.hi) - (1 : Rat)) = N3.frac (1291250312899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5040830206232774005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24627942818605772356949 : Int) * (1291250312899 : Int) * (11084902850794854253994977525760000 : Int) = (31800838870583383554837960966985151 : Int) * 5040830206232774005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.hi) - (1 : Rat))) = N3.frac (31800838870583383554837960966985151) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008166041246554801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16914219437858359152214016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (206938485790000000 : Int) * (3283090339 : Int) * (16914219437858359152214016 : Int) = (5307794870815920178203125 : Int) * 1008166041246554801 * 2147483648 := rfl
  have hBridge72 : (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.hi) = N3.frac (5307794870815920178203125) (16914219437858359152214016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16914219437858359152214016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11084902850794854253994977525760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31800838870583383554837960966985151 : Int) * 16914219437858359152214016 + (5307794870815920178203125 : Int) * 11084902850794854253994977525760000) * (11084902850794854253994977525760000 : Int) = (35279355317121305002825160966985151 : Int) * 11084902850794854253994977525760000 * 16914219437858359152214016 := rfl
  have hBridge77 : ((q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.hi)) = N3.frac (35279355317121305002825160966985151) (11084902850794854253994977525760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (426342417338263625153652981760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3499359616605 : Int) * 426342417338263625153652981760000 ≤ (1356898281373591288171108920870733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 259114521844131134685761983479808 rfl
  have hInt80 : (1356898281373591288171108920870733 : Int) * 1099511627776 < ((3499359616605 : Int)+1) * 426342417338263625153652981760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167227895494132490467890998280191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.lo))) = N3.frac (3499359616605) 1099511627776 := root129_rdn_cert (3499359616605 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11084902850794854253994977525760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3499359616746 : Int)-1) * 11084902850794854253994977525760000 < (35279355317121305002825160966985151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2887645227667573840659606379954175 rfl
  have hInt84 : (35279355317121305002825160966985151 : Int) * 1099511627776 ≤ (3499359616746 : Int) * 11084902850794854253994977525760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8197257623127280413335371145805824 rfl
  have hBridge85 : (rup ((q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.hi))) = N3.frac (3499359616746) 1099511627776 := root129_rup_cert (3499359616746 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G037082F02.g.lo = N3.frac (3499359616605) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3499359616605 : Int) * 1099511627776 = (3499359616605 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.lo))) = q11EdgeS002G037082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G037082F02.g.hi = N3.frac (1749679808373) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3499359616746 : Int) * 549755813888 = (1749679808373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G037082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G037082Y * q11EdgeS002G037082F02AtanValue.hi))) = q11EdgeS002G037082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G037082F02.l.lo = N3.frac (1745136784197) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1745136784197 : Int) * 1099511627776 = (1745136784197 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.lo) = q11EdgeS002G037082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G037082F02.l.hi = N3.frac (3490273568451) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3490273568451 : Int) * 2199023255552 = (3490273568451 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G037082F02LogValue.hi) = q11EdgeS002G037082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G037082F02.a.lo = N3.frac (840471126783) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (840471126783 : Int) * 549755813888 = (840471126783 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G037082F02AtanValue.lo = q11EdgeS002G037082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G037082F02.a.hi = N3.frac (3283090339) (2147483648) := rfl
  have hInt112 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (3283090339 : Int) * 2147483648 = (3283090339 : Int) * 2147483648 := rfl
  have hBridge115 : q11EdgeS002G037082F02AtanValue.hi = q11EdgeS002G037082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G037082F02_exact : edge (q11EdgeS002G037082X + frequencyEdge 2) q11EdgeS002G037082Y = q11EdgeS002G037082F02 := by
  rw [q11EdgeS002G037082F02U_exact]
  exact q11EdgeS002G037082F02AtU_exact

end Li2Lean.P0.Q11Data
end
