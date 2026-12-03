/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G033.Coordinates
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
def q11EdgeS002G033082P08U : Rat := ((21853161412311901 : Rat) / 19218764272370000)
def q11EdgeS002G033082P08LogArgument : Rat := ((492091838704455548377726682796301 : Rat) / 369360900156925575545416900000000)
def q11EdgeS002G033082P08AtanArgument : Rat := ((3121880201758843 : Rat) / 544568261718750)
theorem q11EdgeS002G033082P08U_exact : q11EdgeS002G033082X - pinnedEdge 8 = q11EdgeS002G033082P08U := by
  have hBridge1 : q11EdgeS002G033082X = N3.frac (45876616752774401) (19218764272370000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((45876616752774401 : Int) * 32 - (40 : Int) * 19218764272370000) * (19218764272370000 : Int) = (21853161412311901 : Int) * 19218764272370000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G033082X - pinnedEdge 8) = N3.frac (21853161412311901) (19218764272370000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G033082P08U = N3.frac (21853161412311901) (19218764272370000) := rfl
  have hInt9 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21853161412311901 : Int) * 19218764272370000 = (21853161412311901 : Int) * 19218764272370000 := rfl
  have hBridge12 : (q11EdgeS002G033082X - pinnedEdge 8) = q11EdgeS002G033082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G033082P08LogArgument_exact : q11EdgeS002G033082P08U ^ 2 + q11EdgeS002G033082Y ^ 2 = q11EdgeS002G033082P08LogArgument := by
  have hBridge1 : q11EdgeS002G033082P08U = N3.frac (21853161412311901) (19218764272370000) := rfl
  have hInt2 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21853161412311901 : Int) * (21853161412311901 : Int) * (369360900156925575545416900000000 : Int) = (477560663712557879539225706233801 : Int) * 19218764272370000 * 19218764272370000 := rfl
  have hBridge6 : (q11EdgeS002G033082P08U * q11EdgeS002G033082P08U) = N3.frac (477560663712557879539225706233801) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08U ^ 2) = (q11EdgeS002G033082P08U * q11EdgeS002G033082P08U) := pow_two q11EdgeS002G033082P08U
  have hBridge8 : (q11EdgeS002G033082P08U ^ 2) = N3.frac (477560663712557879539225706233801) (369360900156925575545416900000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt10 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3049582265625 : Int) * (3049582265625 : Int) * (236390976100432368349066816 : Int) = (9299951994814508056640625 : Int) * 15375011417896 * 15375011417896 := rfl
  have hBridge14 : (q11EdgeS002G033082Y * q11EdgeS002G033082Y) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G033082Y ^ 2) = (q11EdgeS002G033082Y * q11EdgeS002G033082Y) := pow_two q11EdgeS002G033082Y
  have hBridge16 : (q11EdgeS002G033082Y ^ 2) = N3.frac (9299951994814508056640625) (236390976100432368349066816) := hBridge15.trans hBridge14
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236390976100432368349066816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((477560663712557879539225706233801 : Int) * 236390976100432368349066816 + (9299951994814508056640625 : Int) * 369360900156925575545416900000000) * (369360900156925575545416900000000 : Int) = (492091838704455548377726682796301 : Int) * 369360900156925575545416900000000 * 236390976100432368349066816 := rfl
  have hBridge21 : ((q11EdgeS002G033082P08U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G033082P08LogArgument = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := rfl
  have hInt23 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (492091838704455548377726682796301 : Int) * 369360900156925575545416900000000 = (492091838704455548377726682796301 : Int) * 369360900156925575545416900000000 := rfl
  have hBridge26 : ((q11EdgeS002G033082P08U ^ 2) + (q11EdgeS002G033082Y ^ 2)) = q11EdgeS002G033082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G033082P08AtanArgument_exact : q11EdgeS002G033082P08U / q11EdgeS002G033082Y = q11EdgeS002G033082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G033082P08U = N3.frac (21853161412311901) (19218764272370000) := rfl
  have hBridge2 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
  have hInt3 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3049582265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21853161412311901 : Int) * 15375011417896 * (544568261718750 : Int) = (3121880201758843 : Int) * 19218764272370000 * (3049582265625 : Int) := rfl
  have hBridge8 : (q11EdgeS002G033082P08U / q11EdgeS002G033082Y) = N3.frac (3121880201758843) (544568261718750) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G033082P08AtanArgument = N3.frac (3121880201758843) (544568261718750) := rfl
  have hInt10 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3121880201758843 : Int) * 544568261718750 = (3121880201758843 : Int) * 544568261718750 := rfl
  have hBridge13 : (q11EdgeS002G033082P08U / q11EdgeS002G033082Y) = q11EdgeS002G033082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G033082P08LogK : Int := 0
def q11EdgeS002G033082P08LogDown : Rat := ((183107056797 : Rat) / 137438953472)
def q11EdgeS002G033082P08LogUp : Rat := ((1464856454377 : Rat) / 1099511627776)
def q11EdgeS002G033082P08LogY : Rat := ((45668103325 : Rat) / 320546010269)
theorem q11EdgeS002G033082P08LogK_exact : logRed q11EdgeS002G033082P08LogArgument = q11EdgeS002G033082P08LogK := by
  have hBridge1 : q11EdgeS002G033082P08LogArgument = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := rfl
  have hInt2 : (369360900156925575545416900000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-129990604411556513093854736106299 : Int) * 492091838704455548377726682796301 + (173183776387834748342695382815869 : Int) * 369360900156925575545416900000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G033082P08LogArgument.num = (492091838704455548377726682796301 : Int) ∧ q11EdgeS002G033082P08LogArgument.den = (369360900156925575545416900000000 : Nat) := N3.canonical hInt2 (-129990604411556513093854736106299) (173183776387834748342695382815869) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 108 ≤ 492091838704455548377726682796301 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (492091838704455548377726682796301 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 492091838704455548377726682796301 = 108 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 108 ≤ 369360900156925575545416900000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (369360900156925575545416900000000 : Nat) < 2 ^ (108 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 369360900156925575545416900000000 = 108 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (492091838704455548377726682796301 : Int) * 1 * (369360900156925575545416900000000 : Int) = (492091838704455548377726682796301 : Int) * 369360900156925575545416900000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G033082P08LogArgument / pow2z (0 : Int)) = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (492091838704455548377726682796301 : Int) * 3 ≤ (4 : Int) * 369360900156925575545416900000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1168084514335657048487551611097 rfl
  have hBridge42 : (q11EdgeS002G033082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt45 : (2 : Int) * 369360900156925575545416900000000 ≤ (492091838704455548377726682796301 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737553715799515494042346248388903 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G033082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (108 : Int) - 108 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G033082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G033082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 492091838704455548377726682796301 : Int) - (Nat.log2 369360900156925575545416900000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G033082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS002G033082P08LogDown_exact : rdn (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK) = q11EdgeS002G033082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogArgument = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (492091838704455548377726682796301 : Int) * 1 * (369360900156925575545416900000000 : Int) = (492091838704455548377726682796301 : Int) * 369360900156925575545416900000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK) = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (369360900156925575545416900000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1464856454376 : Int) * 369360900156925575545416900000000 ≤ (492091838704455548377726682796301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219018386256448613040373541656576 rfl
  have hInt18 : (492091838704455548377726682796301 : Int) * 1099511627776 < ((1464856454376 : Int)+1) * 369360900156925575545416900000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 150342513900476962505043358343423 rfl
  have hBridge19 : (rdn (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK)) = N3.frac (1464856454376) 1099511627776 := root129_rdn_cert (1464856454376 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P08LogDown = N3.frac (183107056797) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464856454376 : Int) * 137438953472 = (183107056797 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK)) = q11EdgeS002G033082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P08LogUp_exact : rup (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK) = q11EdgeS002G033082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G033082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS002G033082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G033082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogArgument = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := rfl
  have hInt10 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (369360900156925575545416900000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (492091838704455548377726682796301 : Int) * 1 * (369360900156925575545416900000000 : Int) = (492091838704455548377726682796301 : Int) * 369360900156925575545416900000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK) = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (369360900156925575545416900000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1464856454377 : Int)-1) * 369360900156925575545416900000000 < (492091838704455548377726682796301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219018386256448613040373541656575 rfl
  have hInt18 : (492091838704455548377726682796301 : Int) * 1099511627776 ≤ (1464856454377 : Int) * 369360900156925575545416900000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150342513900476962505043358343424 rfl
  have hBridge19 : (rup (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK)) = N3.frac (1464856454377) 1099511627776 := root129_rup_cert (1464856454377 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G033082P08LogUp = N3.frac (1464856454377) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1464856454377 : Int) * 1099511627776 = (1464856454377 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G033082P08LogArgument / pow2z q11EdgeS002G033082P08LogK)) = q11EdgeS002G033082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G033082P08LogY_exact : logCoordinate q11EdgeS002G033082P08LogDown = q11EdgeS002G033082P08LogY := by
  have hBridge1 : q11EdgeS002G033082P08LogDown = N3.frac (183107056797) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183107056797 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (45668103325 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS002G033082P08LogDown - (1 : Rat)) = N3.frac (45668103325) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183107056797 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (320546010269 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS002G033082P08LogDown + (1 : Rat)) = N3.frac (320546010269) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45668103325 : Int) * 137438953472 * (320546010269 : Int) = (45668103325 : Int) * 137438953472 * (320546010269 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G033082P08LogDown - (1 : Rat)) / (q11EdgeS002G033082P08LogDown + (1 : Rat))) = N3.frac (45668103325) (320546010269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G033082P08LogDown = ((q11EdgeS002G033082P08LogDown - (1 : Rat)) / (q11EdgeS002G033082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G033082P08LogDown = N3.frac (45668103325) (320546010269) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt23 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45668103325 : Int) * 320546010269 = (45668103325 : Int) * 320546010269 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G033082P08LogDown = q11EdgeS002G033082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G033082P08LogH0 : Rat := ((7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468 : Rat) / 7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093)
def q11EdgeS002G033082P08LogH1 : Rat := ((26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471 : Rat) / 77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413)
def q11EdgeS002G033082P08LogH2 : Rat := ((762827625766130955616737497696693566770777054627780394828255825030285408 : Rat) / 3758767761804157644074716227880530394733125906687364652545419381460317665)
def q11EdgeS002G033082P08LogH3 : Rat := ((1061968032210479786359137683011275448387397525279 : Rat) / 7316354454800048168860506315292956525278056704453)
def q11EdgeS002G033082P08LogH4 : Rat := ((1149017372644838272476596 : Rat) / 10172224725238011491783739)
def q11EdgeS002G033082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P08LogP1 : Rat := ((2085575661302876055625 : Rat) / 102749744699373853452361)
def q11EdgeS002G033082P08LogP2 : Rat := ((4349625839018928780914098191320958094140625 : Rat) / 10557510035786505294171004783972520238496474321)
def q11EdgeS002G033082P08LogP3 : Rat := ((9071473785631979501333478888459163482481872607277354924072265625 : Rat) / 1084781460838140734220697324063645135565115701785675224399832433321881)
def q11EdgeS002G033082P08LogP4 : Rat := ((18919244939461120150129821363452503664979914152901411266959520122413132299957275390625 : Rat) / 111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041)
def q11EdgeS002G033082P08LogP5 : Rat := ((39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625 : Rat) / 11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801)
def q11EdgeS002G033082P08LogP6 : Rat := ((82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625 : Rat) / 1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161)
theorem q11EdgeS002G033082P08LogH6_exact : hsum (q11EdgeS002G033082P08LogY ^ 2) 6 0 = q11EdgeS002G033082P08LogH6 := by
  have hBridge1 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt2 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge6 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge8 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G033082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G033082P08LogH5_exact : hsum (q11EdgeS002G033082P08LogY ^ 2) 5 1 = q11EdgeS002G033082P08LogH5 := by
  have hBridge1 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt2 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge6 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge8 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2085575661302876055625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 102749744699373853452361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH6)) = q11EdgeS002G033082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 5 0 q11EdgeS002G033082P08LogH6 q11EdgeS002G033082P08LogH5 q11EdgeS002G033082P08LogH6_exact hBridge32
theorem q11EdgeS002G033082P08LogH4_exact : hsum (q11EdgeS002G033082P08LogY ^ 2) 4 2 = q11EdgeS002G033082P08LogH4 := by
  have hBridge1 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt2 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge6 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge8 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogH4 = N3.frac (1149017372644838272476596) (10172224725238011491783739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1130247191693112387975971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2085575661302876055625 : Int) * (1 : Int) * (1130247191693112387975971 : Int) = (2085575661302876055625 : Int) * 102749744699373853452361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH5) = N3.frac (2085575661302876055625) (1130247191693112387975971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1130247191693112387975971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10172224725238011491783739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1130247191693112387975971 + (2085575661302876055625 : Int) * 9) * (10172224725238011491783739 : Int) = (1149017372644838272476596 : Int) * 9 * 1130247191693112387975971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH5)) = N3.frac (1149017372644838272476596) (10172224725238011491783739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10172224725238011491783739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10172224725238011491783739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1149017372644838272476596 : Int) * 10172224725238011491783739 = (1149017372644838272476596 : Int) * 10172224725238011491783739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH5)) = q11EdgeS002G033082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 4 1 q11EdgeS002G033082P08LogH5 q11EdgeS002G033082P08LogH4 q11EdgeS002G033082P08LogH5_exact hBridge32
theorem q11EdgeS002G033082P08LogH3_exact : hsum (q11EdgeS002G033082P08LogY ^ 2) 3 3 = q11EdgeS002G033082P08LogH3 := by
  have hBridge1 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt2 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge6 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge8 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogH3 = N3.frac (1061968032210479786359137683011275448387397525279) (7316354454800048168860506315292956525278056704453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P08LogH4 = N3.frac (1149017372644838272476596) (10172224725238011491783739) := rfl
  have hInt19 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10172224725238011491783739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1045193493542864024122929473613279503611150957779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2085575661302876055625 : Int) * (1149017372644838272476596 : Int) * (1045193493542864024122929473613279503611150957779 : Int) = (2396362666802251748029744199713706396606652500 : Int) * 102749744699373853452361 * 10172224725238011491783739 := rfl
  have hBridge23 : ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH4) = N3.frac (2396362666802251748029744199713706396606652500) (1045193493542864024122929473613279503611150957779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1045193493542864024122929473613279503611150957779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7316354454800048168860506315292956525278056704453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1045193493542864024122929473613279503611150957779 + (2396362666802251748029744199713706396606652500 : Int) * 7) * (7316354454800048168860506315292956525278056704453 : Int) = (1061968032210479786359137683011275448387397525279 : Int) * 7 * 1045193493542864024122929473613279503611150957779 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH4)) = N3.frac (1061968032210479786359137683011275448387397525279) (7316354454800048168860506315292956525278056704453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7316354454800048168860506315292956525278056704453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7316354454800048168860506315292956525278056704453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1061968032210479786359137683011275448387397525279 : Int) * 7316354454800048168860506315292956525278056704453 = (1061968032210479786359137683011275448387397525279 : Int) * 7316354454800048168860506315292956525278056704453 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH4)) = q11EdgeS002G033082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 3 2 q11EdgeS002G033082P08LogH4 q11EdgeS002G033082P08LogH3 q11EdgeS002G033082P08LogH4_exact hBridge32
theorem q11EdgeS002G033082P08LogH2_exact : hsum (q11EdgeS002G033082P08LogY ^ 2) 2 4 = q11EdgeS002G033082P08LogH2 := by
  have hBridge1 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt2 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge6 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge8 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogH2 = N3.frac (762827625766130955616737497696693566770777054627780394828255825030285408) (3758767761804157644074716227880530394733125906687364652545419381460317665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P08LogH3 = N3.frac (1061968032210479786359137683011275448387397525279) (7316354454800048168860506315292956525278056704453) := rfl
  have hInt19 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7316354454800048168860506315292956525278056704453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (751753552360831528814943245576106078946625181337472930509083876292063533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2085575661302876055625 : Int) * (1061968032210479786359137683011275448387397525279 : Int) * (751753552360831528814943245576106078946625181337472930509083876292063533 : Int) = (2214814681059885360358850424117497564830374658061492863834389747644375 : Int) * 102749744699373853452361 * 7316354454800048168860506315292956525278056704453 := rfl
  have hBridge23 : ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH3) = N3.frac (2214814681059885360358850424117497564830374658061492863834389747644375) (751753552360831528814943245576106078946625181337472930509083876292063533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (751753552360831528814943245576106078946625181337472930509083876292063533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3758767761804157644074716227880530394733125906687364652545419381460317665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 751753552360831528814943245576106078946625181337472930509083876292063533 + (2214814681059885360358850424117497564830374658061492863834389747644375 : Int) * 5) * (3758767761804157644074716227880530394733125906687364652545419381460317665 : Int) = (762827625766130955616737497696693566770777054627780394828255825030285408 : Int) * 5 * 751753552360831528814943245576106078946625181337472930509083876292063533 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH3)) = N3.frac (762827625766130955616737497696693566770777054627780394828255825030285408) (3758767761804157644074716227880530394733125906687364652545419381460317665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3758767761804157644074716227880530394733125906687364652545419381460317665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3758767761804157644074716227880530394733125906687364652545419381460317665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (762827625766130955616737497696693566770777054627780394828255825030285408 : Int) * 3758767761804157644074716227880530394733125906687364652545419381460317665 = (762827625766130955616737497696693566770777054627780394828255825030285408 : Int) * 3758767761804157644074716227880530394733125906687364652545419381460317665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH3)) = q11EdgeS002G033082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 2 3 q11EdgeS002G033082P08LogH3 q11EdgeS002G033082P08LogH2 q11EdgeS002G033082P08LogH3_exact hBridge32
theorem q11EdgeS002G033082P08LogH1_exact : hsum (q11EdgeS002G033082P08LogY ^ 2) 1 5 = q11EdgeS002G033082P08LogH1 := by
  have hBridge1 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt2 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge6 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge8 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogH1 = N3.frac (26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471) (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P08LogH2 = N3.frac (762827625766130955616737497696693566770777054627780394828255825030285408) (3758767761804157644074716227880530394733125906687364652545419381460317665) := rfl
  have hInt19 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3758767761804157644074716227880530394733125906687364652545419381460317665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2085575661302876055625 : Int) * (762827625766130955616737497696693566770777054627780394828255825030285408 : Int) * (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) = (318186946013460284317353666395335411113163612259362345745739580459785021678371535708606764000 : Int) * 102749744699373853452361 * 3758767761804157644074716227880530394733125906687364652545419381460317665 := rfl
  have hBridge23 : ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH2) = N3.frac (318186946013460284317353666395335411113163612259362345745739580459785021678371535708606764000) (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 + (318186946013460284317353666395335411113163612259362345745739580459785021678371535708606764000 : Int) * 3) * (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) = (26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471 : Int) * 3 * 77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH2)) = N3.frac (26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471) (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471 : Int) * 77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 = (26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471 : Int) * 77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH2)) = q11EdgeS002G033082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 1 4 q11EdgeS002G033082P08LogH2 q11EdgeS002G033082P08LogH1 q11EdgeS002G033082P08LogH2_exact hBridge32
theorem q11EdgeS002G033082P08LogH0_exact : hsum (q11EdgeS002G033082P08LogY ^ 2) 0 6 = q11EdgeS002G033082P08LogH0 := by
  have hBridge1 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt2 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge6 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge8 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G033082P08LogH0 = N3.frac (7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468) (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G033082P08LogH1 = N3.frac (26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471) (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413) := rfl
  have hInt19 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2085575661302876055625 : Int) * (26065682139987731608970694715781843734364024188277788217053942351085462231032061455160873714471 : Int) * (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) = (54361952266415478876004143397112104759826993429341732526447956148501356377128130019354664304847104320798718963449375 : Int) * 102749744699373853452361 * 77242485581922813973960023148159524969752581728055277613924608311877031628061069758356800851413 := rfl
  have hBridge23 : ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH1) = N3.frac (54361952266415478876004143397112104759826993429341732526447956148501356377128130019354664304847104320798718963449375) (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 + (54361952266415478876004143397112104759826993429341732526447956148501356377128130019354664304847104320798718963449375 : Int) * 1) * (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) = (7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468 : Int) * 1 * 7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH1)) = N3.frac (7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468) (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468 : Int) * 7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 = (7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468 : Int) * 7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G033082P08LogY ^ 2) * q11EdgeS002G033082P08LogH1)) = q11EdgeS002G033082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 0 5 q11EdgeS002G033082P08LogH1 q11EdgeS002G033082P08LogH0 q11EdgeS002G033082P08LogH1_exact hBridge32
theorem q11EdgeS002G033082P08LogP0_exact : (q11EdgeS002G033082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P08LogP0 := by
  have hBridge1 : q11EdgeS002G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G033082P08LogP1_exact : (q11EdgeS002G033082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P08LogP1 := by
  have hBridge1 : q11EdgeS002G033082P08LogP1 = N3.frac (2085575661302876055625) (102749744699373853452361) := rfl
  have hBridge2 : q11EdgeS002G033082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt4 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge8 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge10 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2085575661302876055625 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 1 * 102749744699373853452361 := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogP0 * (q11EdgeS002G033082P08LogY ^ 2)) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2085575661302876055625 : Int) * 102749744699373853452361 = (2085575661302876055625 : Int) * 102749744699373853452361 := rfl
  have hBridge19 : (q11EdgeS002G033082P08LogP0 * (q11EdgeS002G033082P08LogY ^ 2)) = q11EdgeS002G033082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 0 q11EdgeS002G033082P08LogP0 q11EdgeS002G033082P08LogP1 q11EdgeS002G033082P08LogP0_exact hBridge19
theorem q11EdgeS002G033082P08LogP2_exact : (q11EdgeS002G033082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P08LogP2 := by
  have hBridge1 : q11EdgeS002G033082P08LogP2 = N3.frac (4349625839018928780914098191320958094140625) (10557510035786505294171004783972520238496474321) := rfl
  have hBridge2 : q11EdgeS002G033082P08LogP1 = N3.frac (2085575661302876055625) (102749744699373853452361) := rfl
  have hBridge3 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt4 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge8 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge10 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge9.trans hBridge8
  have hInt11 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10557510035786505294171004783972520238496474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2085575661302876055625 : Int) * (2085575661302876055625 : Int) * (10557510035786505294171004783972520238496474321 : Int) = (4349625839018928780914098191320958094140625 : Int) * 102749744699373853452361 * 102749744699373853452361 := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogP1 * (q11EdgeS002G033082P08LogY ^ 2)) = N3.frac (4349625839018928780914098191320958094140625) (10557510035786505294171004783972520238496474321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10557510035786505294171004783972520238496474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10557510035786505294171004783972520238496474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4349625839018928780914098191320958094140625 : Int) * 10557510035786505294171004783972520238496474321 = (4349625839018928780914098191320958094140625 : Int) * 10557510035786505294171004783972520238496474321 := rfl
  have hBridge19 : (q11EdgeS002G033082P08LogP1 * (q11EdgeS002G033082P08LogY ^ 2)) = q11EdgeS002G033082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 1 q11EdgeS002G033082P08LogP1 q11EdgeS002G033082P08LogP2 q11EdgeS002G033082P08LogP1_exact hBridge19
theorem q11EdgeS002G033082P08LogP3_exact : (q11EdgeS002G033082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P08LogP3 := by
  have hBridge1 : q11EdgeS002G033082P08LogP3 = N3.frac (9071473785631979501333478888459163482481872607277354924072265625) (1084781460838140734220697324063645135565115701785675224399832433321881) := rfl
  have hBridge2 : q11EdgeS002G033082P08LogP2 = N3.frac (4349625839018928780914098191320958094140625) (10557510035786505294171004783972520238496474321) := rfl
  have hBridge3 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt4 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge8 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge10 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge9.trans hBridge8
  have hInt11 : (10557510035786505294171004783972520238496474321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1084781460838140734220697324063645135565115701785675224399832433321881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4349625839018928780914098191320958094140625 : Int) * (2085575661302876055625 : Int) * (1084781460838140734220697324063645135565115701785675224399832433321881 : Int) = (9071473785631979501333478888459163482481872607277354924072265625 : Int) * 10557510035786505294171004783972520238496474321 * 102749744699373853452361 := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogP2 * (q11EdgeS002G033082P08LogY ^ 2)) = N3.frac (9071473785631979501333478888459163482481872607277354924072265625) (1084781460838140734220697324063645135565115701785675224399832433321881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1084781460838140734220697324063645135565115701785675224399832433321881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1084781460838140734220697324063645135565115701785675224399832433321881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9071473785631979501333478888459163482481872607277354924072265625 : Int) * 1084781460838140734220697324063645135565115701785675224399832433321881 = (9071473785631979501333478888459163482481872607277354924072265625 : Int) * 1084781460838140734220697324063645135565115701785675224399832433321881 := rfl
  have hBridge19 : (q11EdgeS002G033082P08LogP2 * (q11EdgeS002G033082P08LogY ^ 2)) = q11EdgeS002G033082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 2 q11EdgeS002G033082P08LogP2 q11EdgeS002G033082P08LogP3 q11EdgeS002G033082P08LogP2_exact hBridge19
theorem q11EdgeS002G033082P08LogP4_exact : (q11EdgeS002G033082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P08LogP4 := by
  have hBridge1 : q11EdgeS002G033082P08LogP4 = N3.frac (18919244939461120150129821363452503664979914152901411266959520122413132299957275390625) (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041) := rfl
  have hBridge2 : q11EdgeS002G033082P08LogP3 = N3.frac (9071473785631979501333478888459163482481872607277354924072265625) (1084781460838140734220697324063645135565115701785675224399832433321881) := rfl
  have hBridge3 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt4 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge8 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge10 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge9.trans hBridge8
  have hInt11 : (1084781460838140734220697324063645135565115701785675224399832433321881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9071473785631979501333478888459163482481872607277354924072265625 : Int) * (2085575661302876055625 : Int) * (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 : Int) = (18919244939461120150129821363452503664979914152901411266959520122413132299957275390625 : Int) * 1084781460838140734220697324063645135565115701785675224399832433321881 * 102749744699373853452361 := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogP3 * (q11EdgeS002G033082P08LogY ^ 2)) = N3.frac (18919244939461120150129821363452503664979914152901411266959520122413132299957275390625) (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18919244939461120150129821363452503664979914152901411266959520122413132299957275390625 : Int) * 111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 = (18919244939461120150129821363452503664979914152901411266959520122413132299957275390625 : Int) * 111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 := rfl
  have hBridge19 : (q11EdgeS002G033082P08LogP3 * (q11EdgeS002G033082P08LogY ^ 2)) = q11EdgeS002G033082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 3 q11EdgeS002G033082P08LogP3 q11EdgeS002G033082P08LogP4 q11EdgeS002G033082P08LogP3_exact hBridge19
theorem q11EdgeS002G033082P08LogP5_exact : (q11EdgeS002G033082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P08LogP5 := by
  have hBridge1 : q11EdgeS002G033082P08LogP5 = N3.frac (39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625) (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801) := rfl
  have hBridge2 : q11EdgeS002G033082P08LogP4 = N3.frac (18919244939461120150129821363452503664979914152901411266959520122413132299957275390625) (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041) := rfl
  have hBridge3 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt4 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge8 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge10 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge9.trans hBridge8
  have hInt11 : (111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18919244939461120150129821363452503664979914152901411266959520122413132299957275390625 : Int) * (2085575661302876055625 : Int) * (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 : Int) = (39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625 : Int) * 111461018155732776297200610603404797936150911584495350092243302037340593979886103547412411041 * 102749744699373853452361 := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogP4 * (q11EdgeS002G033082P08LogY ^ 2)) = N3.frac (39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625) (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625 : Int) * 11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 = (39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625 : Int) * 11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 := rfl
  have hBridge19 : (q11EdgeS002G033082P08LogP4 * (q11EdgeS002G033082P08LogY ^ 2)) = q11EdgeS002G033082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 4 q11EdgeS002G033082P08LogP4 q11EdgeS002G033082P08LogP5 q11EdgeS002G033082P08LogP4_exact hBridge19
theorem q11EdgeS002G033082P08LogP6_exact : (q11EdgeS002G033082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P08LogP6 := by
  have hBridge1 : q11EdgeS002G033082P08LogP6 = N3.frac (82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625) (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161) := rfl
  have hBridge2 : q11EdgeS002G033082P08LogP5 = N3.frac (39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625) (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801) := rfl
  have hBridge3 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hInt4 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge8 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge10 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge9.trans hBridge8
  have hInt11 : (11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39457516775967716923574647410009904699443760853240588714403841233577202652783151562274111504459381103515625 : Int) * (2085575661302876055625 : Int) * (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 : Int) = (82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625 : Int) * 11452591159433816674245034087449227086545068375132640414674386239921429094616151726589094269331567280574936643917801 * 102749744699373853452361 := rfl
  have hBridge15 : (q11EdgeS002G033082P08LogP5 * (q11EdgeS002G033082P08LogY ^ 2)) = N3.frac (82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625) (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625 : Int) * 1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 = (82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625 : Int) * 1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 := rfl
  have hBridge19 : (q11EdgeS002G033082P08LogP5 * (q11EdgeS002G033082P08LogY ^ 2)) = q11EdgeS002G033082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08LogY ^ 2) 5 q11EdgeS002G033082P08LogP5 q11EdgeS002G033082P08LogP6 q11EdgeS002G033082P08LogP5_exact hBridge19
def q11EdgeS002G033082P08LogPositive : QI := ⟨((315440152929 : Rat) / 1099511627776), ((19715009561 : Rat) / 68719476736)⟩
theorem q11EdgeS002G033082P08LogPositive_exact : logPos q11EdgeS002G033082P08LogArgument q11EdgeS002G033082P08LogK = q11EdgeS002G033082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G033082P08LogArgument q11EdgeS002G033082P08LogK q11EdgeS002G033082P08LogDown q11EdgeS002G033082P08LogUp q11EdgeS002G033082P08LogY q11EdgeS002G033082P08LogH0 q11EdgeS002G033082P08LogP6 q11EdgeS002G033082P08LogPositive
    q11EdgeS002G033082P08LogDown_exact q11EdgeS002G033082P08LogUp_exact q11EdgeS002G033082P08LogY_exact q11EdgeS002G033082P08LogH0_exact q11EdgeS002G033082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P08LogDown = N3.frac (183107056797) (137438953472) := rfl
  have hBridge5 : q11EdgeS002G033082P08LogUp = N3.frac (1464856454377) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P08LogY = N3.frac (45668103325) (320546010269) := rfl
  have hBridge7 : q11EdgeS002G033082P08LogH0 = N3.frac (7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468) (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093) := rfl
  have hBridge8 : q11EdgeS002G033082P08LogP6 = N3.frac (82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625) (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (183107056797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183107056796 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G033082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (320546010269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320546010268 rfl
  have hInt15 : (0 : Int) * 320546010269 ≤ (45668103325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45668103325 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G033082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45668103325 : Int) * (7991007625754050434127812765999426475735559377396261539895797620414051718946121276545596992951623229759229813198485468 : Int) * (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 : Int) = (364934161923798906263010059653915855184632131023605141472684895462358043182725326565265222547924026383114721981568883086134981100 : Int) * 320546010269 * 7936645673487634955251808622602314370975732383966919807369349664265550362568993146526242328646776125438431094235036093 := rfl
  have hBridge21 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0) = N3.frac (364934161923798906263010059653915855184632131023605141472684895462358043182725326565265222547924026383114721981568883086134981100) (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (364934161923798906263010059653915855184632131023605141472684895462358043182725326565265222547924026383114721981568883086134981100 : Int) * (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 : Int) = (729868323847597812526020119307831710369264262047210282945369790924716086365450653130530445095848052766229443963137766172269962200 : Int) * 1 * 2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) = N3.frac (729868323847597812526020119307831710369264262047210282945369790924716086365450653130530445095848052766229443963137766172269962200) (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (377202779719562818114630776681295678158434584742416537286413340026449752966012349164342744520295349799349700199653183148506385752271005381562546335309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45668103325 : Int) * (82291636643408197183407450649122193792883349951372842218817225410628354873283772257549260137738717640137600979864597320556640625 : Int) * (377202779719562818114630776681295678158434584742416537286413340026449752966012349164342744520295349799349700199653183148506385752271005381562546335309 : Int) = (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125 : Int) * 320546010269 * 1176750817778130659409279901191717796574234374228983510413424817626769015232513685217284605092560007312058129292295812288784415836553378161 := rfl
  have hBridge31 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) = N3.frac (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125) (377202779719562818114630776681295678158434584742416537286413340026449752966012349164342744520295349799349700199653183148506385752271005381562546335309) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (320546010269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (45668103325 : Int) * (45668103325 : Int) * (102749744699373853452361 : Int) = (2085575661302876055625 : Int) * 320546010269 * 320546010269 := rfl
  have hBridge36 : (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) = N3.frac (2085575661302876055625) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G033082P08LogY ^ 2) = (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogY) := pow_two q11EdgeS002G033082P08LogY
  have hBridge38 : (q11EdgeS002G033082P08LogY ^ 2) = N3.frac (2085575661302876055625) (102749744699373853452361) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 102749744699373853452361 - (2085575661302876055625 : Int) * 1) * (102749744699373853452361 : Int) = (100664169038070977396736 : Int) * 1 * 102749744699373853452361 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2)) = N3.frac (100664169038070977396736) (102749744699373853452361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (377202779719562818114630776681295678158434584742416537286413340026449752966012349164342744520295349799349700199653183148506385752271005381562546335309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (102749744699373853452361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (369546459608397575603639740154236409211267323895968750501717786092086840591266127423262766929019233576152270397680630100998904565741687272945099997184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (100664169038070977396736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125 : Int) * 102749744699373853452361 * (369546459608397575603639740154236409211267323895968750501717786092086840591266127423262766929019233576152270397680630100998904565741687272945099997184 : Int) = (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125 : Int) * 377202779719562818114630776681295678158434584742416537286413340026449752966012349164342744520295349799349700199653183148506385752271005381562546335309 * (100664169038070977396736 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))) = N3.frac (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125) (369546459608397575603639740154236409211267323895968750501717786092086840591266127423262766929019233576152270397680630100998904565741687272945099997184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (369546459608397575603639740154236409211267323895968750501717786092086840591266127423262766929019233576152270397680630100998904565741687272945099997184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125 : Int) * (184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 : Int) = (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125 : Int) * 1 * 369546459608397575603639740154236409211267323895968750501717786092086840591266127423262766929019233576152270397680630100998904565741687272945099997184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2)))) = N3.frac (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125) (184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS002G033082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS002G033082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS002G033082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G033082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1464856454377 : Int) * 137438953472 - (183107056797 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS002G033082P08LogUp - q11EdgeS002G033082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1464856454376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (183107056797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1464856454376 : Int) = (1 : Int) * 1099511627776 * (183107056797 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G033082P08LogUp - q11EdgeS002G033082P08LogDown) / q11EdgeS002G033082P08LogDown) = N3.frac (1) (1464856454376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((729868323847597812526020119307831710369264262047210282945369790924716086365450653130530445095848052766229443963137766172269962200 : Int) * 184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 - (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125 : Int) * 2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017) * (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) = (583107843826344334876467985926723030807130472027042721385982413561814497504489446384918143431973115052360690555335586840351542499891681090226182619825 : Int) * 2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 * 184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) = N3.frac (583107843826344334876467985926723030807130472027042721385982413561814497504489446384918143431973115052360690555335586840351542499891681090226182619825) (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G033082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((583107843826344334876467985926723030807130472027042721385982413561814497504489446384918143431973115052360690555335586840351542499891681090226182619825 : Int) * 1 + (0 : Int) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512) * (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) = (583107843826344334876467985926723030807130472027042721385982413561814497504489446384918143431973115052360690555335586840351542499891681090226182619825 : Int) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) + ((q11EdgeS002G033082P08LogK : Rat) * L2.lo)) = N3.frac (583107843826344334876467985926723030807130472027042721385982413561814497504489446384918143431973115052360690555335586840351542499891681090226182619825) (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (225833947538465185091113174538700027851330031269758680862160869278497513694662633425327246456622864963204165243027051728388219456842142222355338887168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((729868323847597812526020119307831710369264262047210282945369790924716086365450653130530445095848052766229443963137766172269962200 : Int) * 184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 + (3758102965014521729123825431818950666684070475251428684047867309342391263527890593503528123247555489042804128766077674944698810577392578125 : Int) * 2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017) * (225833947538465185091113174538700027851330031269758680862160869278497513694662633425327246456622864963204165243027051728388219456842142222355338887168 : Int) = (64789760434335844456309718218605243367460820743788030204612649401207508701113561575836859609894525973756323479364141963689472372075006102547646593175 : Int) * 2544060105555181855410669602221504207861953388300856127529315059357516808862977150367391495156391972778531365659912786166363639017 * 184773229804198787801819870077118204605633661947984375250858893046043420295633063711631383464509616788076135198840315050499452282870843636472549998592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) = N3.frac (64789760434335844456309718218605243367460820743788030204612649401207508701113561575836859609894525973756323479364141963689472372075006102547646593175) (225833947538465185091113174538700027851330031269758680862160869278497513694662633425327246456622864963204165243027051728388219456842142222355338887168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (225833947538465185091113174538700027851330031269758680862160869278497513694662633425327246456622864963204165243027051728388219456842142222355338887168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1464856454376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((64789760434335844456309718218605243367460820743788030204612649401207508701113561575836859609894525973756323479364141963689472372075006102547646593175 : Int) * 1464856454376 + (1 : Int) * 225833947538465185091113174538700027851330031269758680862160869278497513694662633425327246456622864963204165243027051728388219456842142222355338887168) * (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) = (583107843910410111846777027649011815906004871077672395763473027604713878432081842559145929480291777682095831432174511256242653618490518166715684683087 : Int) * 225833947538465185091113174538700027851330031269758680862160869278497513694662633425327246456622864963204165243027051728388219456842142222355338887168 * 1464856454376 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) + ((q11EdgeS002G033082P08LogUp - q11EdgeS002G033082P08LogDown) / q11EdgeS002G033082P08LogDown)) = N3.frac (583107843910410111846777027649011815906004871077672395763473027604713878432081842559145929480291777682095831432174511256242653618490518166715684683087) (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G033082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((583107843910410111846777027649011815906004871077672395763473027604713878432081842559145929480291777682095831432174511256242653618490518166715684683087 : Int) * 1 + (0 : Int) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512) * (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Int) = (583107843910410111846777027649011815906004871077672395763473027604713878432081842559145929480291777682095831432174511256242653618490518166715684683087 : Int) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) + ((q11EdgeS002G033082P08LogUp - q11EdgeS002G033082P08LogDown) / q11EdgeS002G033082P08LogDown)) + ((q11EdgeS002G033082P08LogK : Rat) * L2.hi)) = N3.frac (583107843910410111846777027649011815906004871077672395763473027604713878432081842559145929480291777682095831432174511256242653618490518166715684683087) (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (315440152929 : Int) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 ≤ (583107843826344334876467985926723030807130472027042721385982413561814497504489446384918143431973115052360690555335586840351542499891681090226182619825 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1618462055754087905835647131735281348017703785826398752780373646600804973770583024076293854849289764980303655994165688793658656910044186007374556823552 rfl
  have hInt114 : (583107843826344334876467985926723030807130472027042721385982413561814497504489446384918143431973115052360690555335586840351542499891681090226182619825 : Int) * 1099511627776 < ((315440152929 : Int)+1) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 414043472092098759984371439113018902644266495601429374979074176905672649481380676751651363260316019688533831193077776761835318201535093993823493160959 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) + ((q11EdgeS002G033082P08LogK : Rat) * L2.lo))) = N3.frac (315440152929) 1099511627776 := root129_rdn_cert (315440152929 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((315440152976 : Int)-1) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 < (583107843910410111846777027649011815906004871077672395763473027604713878432081842559145929480291777682095831432174511256242653618490518166715684683087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 554507051708169363959233517126313423098693152709849416315836383582638614345720723786329157786889195455620967254431860820835344088990739305176405901311 rfl
  have hInt118 : (583107843910410111846777027649011815906004871077672395763473027604713878432081842559145929480291777682095831432174511256242653618490518166715684683087 : Int) * 1099511627776 ≤ (315440152976 : Int) * 2032505527846186665820018570848300250661970281427828127759447823506477623251963700827945218109605784668837487187243465555493975111579280001198049984512 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1477998476138017301860785053721986827563277128717978711443611439923839008906242977041616060322716589213216519932811604734658631022588540696021644083200 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) + ((q11EdgeS002G033082P08LogUp - q11EdgeS002G033082P08LogDown) / q11EdgeS002G033082P08LogDown)) + ((q11EdgeS002G033082P08LogK : Rat) * L2.hi))) = N3.frac (315440152976) 1099511627776 := root129_rup_cert (315440152976 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G033082P08LogPositive.lo = N3.frac (315440152929) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G033082P08LogPositive.hi = N3.frac (19715009561) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (315440152929 : Int) * 1099511627776 = (315440152929 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) - ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) + ((q11EdgeS002G033082P08LogK : Rat) * L2.lo))) = q11EdgeS002G033082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (315440152976 : Int) * 68719476736 = (19715009561 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogH0)) + ((2 : Rat) * ((q11EdgeS002G033082P08LogY * q11EdgeS002G033082P08LogP6) / ((1 : Rat) - (q11EdgeS002G033082P08LogY ^ 2))))) + ((q11EdgeS002G033082P08LogUp - q11EdgeS002G033082P08LogDown) / q11EdgeS002G033082P08LogDown)) + ((q11EdgeS002G033082P08LogK : Rat) * L2.hi))) = q11EdgeS002G033082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G033082P08LogValue : QI := ⟨((315440152929 : Rat) / 1099511627776), ((19715009561 : Rat) / 68719476736)⟩
theorem q11EdgeS002G033082P08LogValue_exact : logI q11EdgeS002G033082P08LogArgument = q11EdgeS002G033082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G033082P08LogArgument q11EdgeS002G033082P08LogK q11EdgeS002G033082P08LogPositive q11EdgeS002G033082P08LogValue q11EdgeS002G033082P08LogK_exact q11EdgeS002G033082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P08LogArgument = N3.frac (492091838704455548377726682796301) (369360900156925575545416900000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (369360900156925575545416900000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369360900156925575545416899999999 rfl
  have hInt7 : (0 : Int) * 369360900156925575545416900000000 < (492091838704455548377726682796301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492091838704455548377726682796300 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G033082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P08LogPositive.lo = N3.frac (315440152929) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G033082P08LogPositive.hi = N3.frac (19715009561) (68719476736) := rfl
  have hBridge11 : q11EdgeS002G033082P08LogValue.lo = N3.frac (315440152929) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G033082P08LogValue.hi = N3.frac (19715009561) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (315440152929 : Int) * 1099511627776 = (315440152929 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G033082P08LogPositive.lo = q11EdgeS002G033082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (19715009561 : Int) * 68719476736 = (19715009561 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS002G033082P08LogPositive.hi = q11EdgeS002G033082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G033082P08AtanMagnitude : Rat := ((3121880201758843 : Rat) / 544568261718750)
def q11EdgeS002G033082P08AtanReduced : Rat := ((544568261718750 : Rat) / 3121880201758843)
def q11EdgeS002G033082P08AtanRatio : Rat := ((-943607154883843 : Rat) / 13032089068754122)
def q11EdgeS002G033082P08AtanDown : Rat := ((-39805860495 : Rat) / 549755813888)
def q11EdgeS002G033082P08AtanUp : Rat := ((-79611720989 : Rat) / 1099511627776)
def q11EdgeS002G033082P08AtanIndex : Nat := 1
theorem q11EdgeS002G033082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G033082P08AtanArgument = q11EdgeS002G033082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G033082P08AtanArgument = N3.frac (3121880201758843) (544568261718750) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt5 : (0 : Int) * 544568261718750 ≤ (3121880201758843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3121880201758843 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G033082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G033082P08AtanMagnitude = N3.frac (3121880201758843) (544568261718750) := rfl
  have hInt8 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3121880201758843 : Int) * 544568261718750 = (3121880201758843 : Int) * 544568261718750 := rfl
  have hBridge11 : q11EdgeS002G033082P08AtanArgument = q11EdgeS002G033082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G033082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G033082P08AtanMagnitude = q11EdgeS002G033082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G033082P08AtanMagnitude = N3.frac (3121880201758843) (544568261718750) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt5 : (1 : Int) * 544568261718750 < (3121880201758843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2577311940040092 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (544568261718750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3121880201758843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3121880201758843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 544568261718750 * (3121880201758843 : Int) = (544568261718750 : Int) * 1 * (3121880201758843 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G033082P08AtanMagnitude) = N3.frac (544568261718750) (3121880201758843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G033082P08AtanReduced = N3.frac (544568261718750) (3121880201758843) := rfl
  have hInt14 : (3121880201758843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3121880201758843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (544568261718750 : Int) * 3121880201758843 = (544568261718750 : Int) * 3121880201758843 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G033082P08AtanMagnitude) = q11EdgeS002G033082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G033082P08AtanIndex_exact : atIdx q11EdgeS002G033082P08AtanReduced = q11EdgeS002G033082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G033082P08AtanReduced = N3.frac (544568261718750) (3121880201758843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3121880201758843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3121880201758842 rfl
  have hInt12 : (1 : Int) * 3121880201758843 ≤ (544568261718750 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1234665891991157 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G033082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3121880201758843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3121880201758842 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (544568261718750 : Int) * 8 < (3 : Int) * 3121880201758843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5009094511526528 rfl
  have hBridge25 : q11EdgeS002G033082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G033082P08AtanIndex]
theorem q11EdgeS002G033082P08AtanRatio_exact : (q11EdgeS002G033082P08AtanReduced - (q11EdgeS002G033082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G033082P08AtanReduced * ((q11EdgeS002G033082P08AtanIndex : Rat) / 4)) = q11EdgeS002G033082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G033082P08AtanReduced = N3.frac (544568261718750) (3121880201758843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G033082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G033082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G033082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3121880201758843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12487520807035372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((544568261718750 : Int) * 4 - (1 : Int) * 3121880201758843) * (12487520807035372 : Int) = (-943607154883843 : Int) * 3121880201758843 * 4 := rfl
  have hBridge16 : (q11EdgeS002G033082P08AtanReduced - ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-943607154883843) (12487520807035372) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3121880201758843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6243760403517686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (544568261718750 : Int) * (1 : Int) * (6243760403517686 : Int) = (272284130859375 : Int) * 3121880201758843 * 4 := rfl
  have hBridge22 : (q11EdgeS002G033082P08AtanReduced * ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (272284130859375) (6243760403517686) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6243760403517686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6243760403517686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6243760403517686 + (272284130859375 : Int) * 1) * (6243760403517686 : Int) = (6516044534377061 : Int) * 1 * 6243760403517686 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G033082P08AtanReduced * ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6516044534377061) (6243760403517686) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12487520807035372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6243760403517686 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13032089068754122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6516044534377061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-943607154883843 : Int) * 6243760403517686 * (13032089068754122 : Int) = (-943607154883843 : Int) * 12487520807035372 * (6516044534377061 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G033082P08AtanReduced - ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P08AtanReduced * ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-943607154883843) (13032089068754122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G033082P08AtanRatio = N3.frac (-943607154883843) (13032089068754122) := rfl
  have hInt35 : (13032089068754122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13032089068754122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-943607154883843 : Int) * 13032089068754122 = (-943607154883843 : Int) * 13032089068754122 := rfl
  have hBridge38 : ((q11EdgeS002G033082P08AtanReduced - ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G033082P08AtanReduced * ((q11EdgeS002G033082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G033082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G033082P08AtanDown_exact : rdn q11EdgeS002G033082P08AtanRatio = q11EdgeS002G033082P08AtanDown := by
  have hBridge1 : q11EdgeS002G033082P08AtanRatio = N3.frac (-943607154883843) (13032089068754122) := rfl
  have hInt2 : 0 < (13032089068754122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-79611720990 : Int) * 13032089068754122 ≤ (-943607154883843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11067722443997612 rfl
  have hInt4 : (-943607154883843 : Int) * 1099511627776 < ((-79611720990 : Int)+1) * 13032089068754122 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1964366624756509 rfl
  have hBridge5 : (rdn q11EdgeS002G033082P08AtanRatio) = N3.frac (-79611720990) 1099511627776 := root129_rdn_cert (-79611720990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79611720990 : Int) * 549755813888 = (-39805860495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G033082P08AtanRatio) = q11EdgeS002G033082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G033082P08AtanUp_exact : rup q11EdgeS002G033082P08AtanRatio = q11EdgeS002G033082P08AtanUp := by
  have hBridge1 : q11EdgeS002G033082P08AtanRatio = N3.frac (-943607154883843) (13032089068754122) := rfl
  have hInt2 : 0 < (13032089068754122 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-79611720989 : Int)-1) * 13032089068754122 < (-943607154883843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11067722443997611 rfl
  have hInt4 : (-943607154883843 : Int) * 1099511627776 ≤ (-79611720989 : Int) * 13032089068754122 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1964366624756510 rfl
  have hBridge5 : (rup q11EdgeS002G033082P08AtanRatio) = N3.frac (-79611720989) 1099511627776 := root129_rup_cert (-79611720989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G033082P08AtanUp = N3.frac (-79611720989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-79611720989 : Int) * 1099511627776 = (-79611720989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G033082P08AtanRatio) = q11EdgeS002G033082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G033082P08AtanH0 : Rat := ((193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273 : Rat) / (77 * 2 ^ 390))
def q11EdgeS002G033082P08AtanH1 : Rat := ((640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997 : Rat) / (231 * 2 ^ 312))
def q11EdgeS002G033082P08AtanH2 : Rat := ((2117809774207988450191646310150000142325875910711675020653315021856599293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G033082P08AtanH3 : Rat := ((1000702799851392943589218037667347987688318476871 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G033082P08AtanH4 : Rat := ((3310285445172503615636759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G033082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G033082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G033082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G033082P08AtanP1 : Rat := ((1584506529747401645025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G033082P08AtanP2 : Rat := ((2510660942812153414213514955436076107250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G033082P08AtanP3 : Rat := ((3978158657867624824128776758273457928359882400620840454959390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G033082P08AtanP4 : Rat := ((6303418369762411076615232462511122916467617159907220060790047112508608597696562890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G033082P08AtanP5 : Rat := ((9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G033082P08AtanP6 : Rat := ((15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G033082P08AtanH6_exact : hsum (-q11EdgeS002G033082P08AtanDown ^ 2) 6 0 = q11EdgeS002G033082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge8 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (-1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G033082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G033082P08AtanH5_exact : hsum (-q11EdgeS002G033082P08AtanDown ^ 2) 5 1 = q11EdgeS002G033082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge8 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (-1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1584506529747401645025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH6)) = q11EdgeS002G033082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P08AtanDown ^ 2) 5 0 q11EdgeS002G033082P08AtanH6 q11EdgeS002G033082P08AtanH5 q11EdgeS002G033082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_484adedbdde06647 : q11EdgeS002G033082P08AtanH4 = N3.frac (3310285445172503615636759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanH4_exact : hsum (-q11EdgeS002G033082P08AtanDown ^ 2) 4 2 = q11EdgeS002G033082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge8 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (-1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P08AtanH4 = N3.frac (3310285445172503615636759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_484adedbdde06647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1584506529747401645025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1584506529747401645025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH5) = N3.frac (-1584506529747401645025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1584506529747401645025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3310285445172503615636759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH5)) = N3.frac (3310285445172503615636759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3310285445172503615636759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3310285445172503615636759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH5)) = q11EdgeS002G033082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P08AtanDown ^ 2) 4 1 q11EdgeS002G033082P08AtanH5 q11EdgeS002G033082P08AtanH4 q11EdgeS002G033082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_133a12bf0542de9b : q11EdgeS002G033082P08AtanH3 = N3.frac (1000702799851392943589218037667347987688318476871) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanH3_exact : hsum (-q11EdgeS002G033082P08AtanDown ^ 2) 3 3 = q11EdgeS002G033082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge8 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (-1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P08AtanH3 = N3.frac (1000702799851392943589218037667347987688318476871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_133a12bf0542de9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P08AtanH4 = N3.frac (3310285445172503615636759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_484adedbdde06647
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1584506529747401645025 : Int) * (3310285445172503615636759 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-582796544800401810830754975013798332162163775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH4) = N3.frac (-582796544800401810830754975013798332162163775) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-582796544800401810830754975013798332162163775 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1000702799851392943589218037667347987688318476871 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH4)) = N3.frac (1000702799851392943589218037667347987688318476871) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1000702799851392943589218037667347987688318476871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1000702799851392943589218037667347987688318476871 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH4)) = q11EdgeS002G033082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P08AtanDown ^ 2) 3 2 q11EdgeS002G033082P08AtanH4 q11EdgeS002G033082P08AtanH3 q11EdgeS002G033082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ceaf904c613a646 : q11EdgeS002G033082P08AtanH2 = N3.frac (2117809774207988450191646310150000142325875910711675020653315021856599293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanH2_exact : hsum (-q11EdgeS002G033082P08AtanDown ^ 2) 2 4 = q11EdgeS002G033082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge8 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (-1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P08AtanH2 = N3.frac (2117809774207988450191646310150000142325875910711675020653315021856599293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ceaf904c613a646
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P08AtanH3 = N3.frac (1000702799851392943589218037667347987688318476871) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_133a12bf0542de9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1584506529747401645025 : Int) * (1000702799851392943589218037667347987688318476871 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-1585620120701039267651699086264739405813130543360807667348487814716775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH3) = N3.frac (-1585620120701039267651699086264739405813130543360807667348487814716775) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-1585620120701039267651699086264739405813130543360807667348487814716775 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2117809774207988450191646310150000142325875910711675020653315021856599293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH3)) = N3.frac (2117809774207988450191646310150000142325875910711675020653315021856599293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2117809774207988450191646310150000142325875910711675020653315021856599293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2117809774207988450191646310150000142325875910711675020653315021856599293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH3)) = q11EdgeS002G033082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P08AtanDown ^ 2) 2 3 q11EdgeS002G033082P08AtanH3 q11EdgeS002G033082P08AtanH2 q11EdgeS002G033082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec881602a2b7dafa : q11EdgeS002G033082P08AtanH1 = N3.frac (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997) (((231 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanH1_exact : hsum (-q11EdgeS002G033082P08AtanDown ^ 2) 1 5 = q11EdgeS002G033082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge8 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (-1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P08AtanH1 = N3.frac (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec881602a2b7dafa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P08AtanH2 = N3.frac (2117809774207988450191646310150000142325875910711675020653315021856599293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ceaf904c613a646
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1584506529747401645025 : Int) * (2117809774207988450191646310150000142325875910711675020653315021856599293 : Int) * (((77 * 2 ^ 312 : Nat) : Int) : Int) = (-671136683199085602475665852772174184717072217408962778408262685307009555810090027648090393465 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH2) = N3.frac (-671136683199085602475665852772174184717072217408962778408262685307009555810090027648090393465) (((77 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 312 : Nat) : Int) + (-671136683199085602475665852772174184717072217408962778408262685307009555810090027648090393465 : Int) * 3) * (((231 * 2 ^ 312 : Nat) : Int) : Int) = (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997 : Int) * 3 * ((77 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH2)) = N3.frac (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997) (((231 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) = (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997 : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH2)) = q11EdgeS002G033082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P08AtanDown ^ 2) 1 4 q11EdgeS002G033082P08AtanH2 q11EdgeS002G033082P08AtanH1 q11EdgeS002G033082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_32d4e6e551285c6d : q11EdgeS002G033082P08AtanH0 = N3.frac (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273) (((77 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanH0_exact : hsum (-q11EdgeS002G033082P08AtanDown ^ 2) 0 6 = q11EdgeS002G033082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge8 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (-1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G033082P08AtanH0 = N3.frac (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32d4e6e551285c6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G033082P08AtanH1 = N3.frac (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997) (((231 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ec881602a2b7dafa
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1584506529747401645025 : Int) * (640451440598488978912950625000494074416193502962860077625408820546855998227528020353649794030997 : Int) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (-338266496538145304961351773778928440846747210476153476041355308648937475943065256315948638091073171066977527880279975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((231 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH1) = N3.frac (-338266496538145304961351773778928440846747210476153476041355308648937475943065256315948638091073171066977527880279975) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 390 : Nat) : Int) + (-338266496538145304961351773778928440846747210476153476041355308648937475943065256315948638091073171066977527880279975 : Int) * 1) * (((77 * 2 ^ 390 : Nat) : Int) : Int) = (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273 : Int) * 1 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH1)) = N3.frac (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273) (((77 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) = (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273 : Int) * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G033082P08AtanDown ^ 2)) * q11EdgeS002G033082P08AtanH1)) = q11EdgeS002G033082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G033082P08AtanDown ^ 2) 0 5 q11EdgeS002G033082P08AtanH1 q11EdgeS002G033082P08AtanH0 q11EdgeS002G033082P08AtanH1_exact hBridge33
theorem q11EdgeS002G033082P08AtanP0_exact : (q11EdgeS002G033082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G033082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G033082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_852aa14b935ac341 : q11EdgeS002G033082P08AtanP1 = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanP1_exact : (q11EdgeS002G033082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G033082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G033082P08AtanP1 = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_852aa14b935ac341
  have hBridge2 : q11EdgeS002G033082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge10 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1584506529747401645025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08AtanP0 * (q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1584506529747401645025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1584506529747401645025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P08AtanP0 * (q11EdgeS002G033082P08AtanDown ^ 2)) = q11EdgeS002G033082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08AtanDown ^ 2) 0 q11EdgeS002G033082P08AtanP0 q11EdgeS002G033082P08AtanP1 q11EdgeS002G033082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9a4dae3ed481224 : q11EdgeS002G033082P08AtanP2 = N3.frac (2510660942812153414213514955436076107250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanP2_exact : (q11EdgeS002G033082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G033082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G033082P08AtanP2 = N3.frac (2510660942812153414213514955436076107250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9a4dae3ed481224
  have hBridge2 : q11EdgeS002G033082P08AtanP1 = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_852aa14b935ac341
  have hBridge3 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge10 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1584506529747401645025 : Int) * (1584506529747401645025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2510660942812153414213514955436076107250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08AtanP1 * (q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (2510660942812153414213514955436076107250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2510660942812153414213514955436076107250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2510660942812153414213514955436076107250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P08AtanP1 * (q11EdgeS002G033082P08AtanDown ^ 2)) = q11EdgeS002G033082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08AtanDown ^ 2) 1 q11EdgeS002G033082P08AtanP1 q11EdgeS002G033082P08AtanP2 q11EdgeS002G033082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_15a7b7f5d5d03873 : q11EdgeS002G033082P08AtanP3 = N3.frac (3978158657867624824128776758273457928359882400620840454959390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanP3_exact : (q11EdgeS002G033082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G033082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G033082P08AtanP3 = N3.frac (3978158657867624824128776758273457928359882400620840454959390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_15a7b7f5d5d03873
  have hBridge2 : q11EdgeS002G033082P08AtanP2 = N3.frac (2510660942812153414213514955436076107250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9a4dae3ed481224
  have hBridge3 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge10 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2510660942812153414213514955436076107250625 : Int) * (1584506529747401645025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3978158657867624824128776758273457928359882400620840454959390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08AtanP2 * (q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (3978158657867624824128776758273457928359882400620840454959390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3978158657867624824128776758273457928359882400620840454959390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3978158657867624824128776758273457928359882400620840454959390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P08AtanP2 * (q11EdgeS002G033082P08AtanDown ^ 2)) = q11EdgeS002G033082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08AtanDown ^ 2) 2 q11EdgeS002G033082P08AtanP2 q11EdgeS002G033082P08AtanP3 q11EdgeS002G033082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1dcd95a2157aaff3 : q11EdgeS002G033082P08AtanP4 = N3.frac (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanP4_exact : (q11EdgeS002G033082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G033082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G033082P08AtanP4 = N3.frac (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1dcd95a2157aaff3
  have hBridge2 : q11EdgeS002G033082P08AtanP3 = N3.frac (3978158657867624824128776758273457928359882400620840454959390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_15a7b7f5d5d03873
  have hBridge3 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge10 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3978158657867624824128776758273457928359882400620840454959390625 : Int) * (1584506529747401645025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08AtanP3 * (q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P08AtanP3 * (q11EdgeS002G033082P08AtanDown ^ 2)) = q11EdgeS002G033082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08AtanDown ^ 2) 3 q11EdgeS002G033082P08AtanP3 q11EdgeS002G033082P08AtanP4 q11EdgeS002G033082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a6bf660433edb8bc : q11EdgeS002G033082P08AtanP5 = N3.frac (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanP5_exact : (q11EdgeS002G033082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G033082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G033082P08AtanP5 = N3.frac (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a6bf660433edb8bc
  have hBridge2 : q11EdgeS002G033082P08AtanP4 = N3.frac (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1dcd95a2157aaff3
  have hBridge3 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge10 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6303418369762411076615232462511122916467617159907220060790047112508608597696562890625 : Int) * (1584506529747401645025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08AtanP4 * (q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P08AtanP4 * (q11EdgeS002G033082P08AtanDown ^ 2)) = q11EdgeS002G033082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08AtanDown ^ 2) 4 q11EdgeS002G033082P08AtanP4 q11EdgeS002G033082P08AtanP5 q11EdgeS002G033082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eb4313dec3ef4158 : q11EdgeS002G033082P08AtanP6 = N3.frac (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanP6_exact : (q11EdgeS002G033082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G033082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G033082P08AtanP6 = N3.frac (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eb4313dec3ef4158
  have hBridge2 : q11EdgeS002G033082P08AtanP5 = N3.frac (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a6bf660433edb8bc
  have hBridge3 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-39805860495 : Int) * (-39805860495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1584506529747401645025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G033082P08AtanDown ^ 2) = (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanDown) := pow_two q11EdgeS002G033082P08AtanDown
  have hBridge10 : (q11EdgeS002G033082P08AtanDown ^ 2) = N3.frac (1584506529747401645025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9987807566618261788519984814774128047718055917073299948018181297796649604791923581446694920866494150390625 : Int) * (1584506529747401645025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G033082P08AtanP5 * (q11EdgeS002G033082P08AtanDown ^ 2)) = N3.frac (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G033082P08AtanP5 * (q11EdgeS002G033082P08AtanDown ^ 2)) = q11EdgeS002G033082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G033082P08AtanDown ^ 2) 5 q11EdgeS002G033082P08AtanP5 q11EdgeS002G033082P08AtanP6 q11EdgeS002G033082P08AtanP5_exact hBridge19
def q11EdgeS002G033082P08AtanSeries : QI := ⟨((-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595 : Rat) / (1001 * 2 ^ 507)), ((-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917 : Rat) / (1001 * 2 ^ 507))⟩
def q11EdgeS002G033082P08AtanShifted : QI := ⟨((34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033 : Rat) / (477313995361328125 * 2 ^ 507)), ((34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G033082P08AtanPositive : QI := ⟨((279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409 : Rat) / (477313995361328125 * 2 ^ 507)), ((279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007 : Rat) / (477313995361328125 * 2 ^ 507))⟩
def q11EdgeS002G033082P08AtanValue : QI := ⟨((1537224967923 : Rat) / 1099511627776), ((1537224967925 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_01ea456a1b2f87a8 : q11EdgeS002G033082P08AtanSeries.lo = N3.frac (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_beab6a5dd96d7964 : q11EdgeS002G033082P08AtanSeries.hi = N3.frac (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917) (((1001 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanSeries_exact : atser q11EdgeS002G033082P08AtanRatio = q11EdgeS002G033082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G033082P08AtanRatio q11EdgeS002G033082P08AtanDown q11EdgeS002G033082P08AtanUp q11EdgeS002G033082P08AtanH0 q11EdgeS002G033082P08AtanP6 q11EdgeS002G033082P08AtanSeries
    q11EdgeS002G033082P08AtanDown_exact q11EdgeS002G033082P08AtanUp_exact q11EdgeS002G033082P08AtanH0_exact q11EdgeS002G033082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P08AtanDown = N3.frac (-39805860495) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G033082P08AtanUp = N3.frac (-79611720989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G033082P08AtanH0 = N3.frac (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273) (((77 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_32d4e6e551285c6d
  have hBridge7 : q11EdgeS002G033082P08AtanP6 = N3.frac (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_eb4313dec3ef4158
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-39805860495 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39805860494 rfl
  have hBridge11 : q11EdgeS002G033082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (-39805860495 : Int) * (193834820039293848253149757839728800390586207914377567703607834587473979413995188636733555465981791106828085208351709273 : Int) * (((77 * 2 ^ 429 : Nat) : Int) : Int) = (-7715761805557561341876578704911277196981376103510778364767230971778025098995994329475025141364215895008630401751621148215835870135 : Int) * 549755813888 * ((77 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanH0) = N3.frac (-7715761805557561341876578704911277196981376103510778364767230971778025098995994329475025141364215895008630401751621148215835870135) (((77 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G033082P08AtanDown) = N3.frac (39805860495) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-39805860495) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (39805860495 : Int) * (15825746307167142060024764322936396862541486378464193029025688241718520303699977923826351175191447671839183139297117871337890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (629957449732356675489192684884059342268282097931088440066148031921209258266906353570411471484550070942323064117617226342047433226318359375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G033082P08AtanDown) * q11EdgeS002G033082P08AtanP6) = N3.frac (629957449732356675489192684884059342268282097931088440066148031921209258266906353570411471484550070942323064117617226342047433226318359375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (629957449732356675489192684884059342268282097931088440066148031921209258266906353570411471484550070942323064117617226342047433226318359375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (629957449732356675489192684884059342268282097931088440066148031921209258266906353570411471484550070942323064117617226342047433226318359375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G033082P08AtanDown) * q11EdgeS002G033082P08AtanP6) / (13 : Rat)) = N3.frac (629957449732356675489192684884059342268282097931088440066148031921209258266906353570411471484550070942323064117617226342047433226318359375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt33 : ((-7715761805557561341876578704911277196981376103510778364767230971778025098995994329475025141364215895008630401751621148215835870135 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (629957449732356675489192684884059342268282097931088440066148031921209258266906353570411471484550070942323064117617226342047433226318359375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanH0) - (((-q11EdgeS002G033082P08AtanDown) * q11EdgeS002G033082P08AtanP6) / (13 : Rat))) = N3.frac (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((77 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt38 : ((-7715761805557561341876578704911277196981376103510778364767230971778025098995994329475025141364215895008630401751621148215835870135 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (629957449732356675489192684884059342268282097931088440066148031921209258266906353570411471484550070942323064117617226342047433226318359375 : Int) * ((77 * 2 ^ 429 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-30315296910388460693139391432626055189074240230654638864281989496223627478521258939135811275799252887957755840826875431837730026456899007199006970721302845 : Int) * ((77 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanH0) + (((-q11EdgeS002G033082P08AtanDown) * q11EdgeS002G033082P08AtanP6) / (13 : Rat))) = N3.frac (-30315296910388460693139391432626055189074240230654638864281989496223627478521258939135811275799252887957755840826875431837730026456899007199006970721302845) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-79611720989 : Int) * 549755813888 - (-39805860495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS002G033082P08AtanUp - q11EdgeS002G033082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt48 : ((-30315296910388460693139391432626055189074240230654638864281989496223627478521258939135811275799252887957755840826875431837730026456899007199006970721302845 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 507 : Nat) : Int)) * (((1001 * 2 ^ 507 : Nat) : Int) : Int) = (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanH0) + (((-q11EdgeS002G033082P08AtanDown) * q11EdgeS002G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P08AtanUp - q11EdgeS002G033082P08AtanDown)) = N3.frac (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917) (((1001 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G033082P08AtanSeries.lo = N3.frac (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01ea456a1b2f87a8
  have hBridge53 : q11EdgeS002G033082P08AtanSeries.hi = N3.frac (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beab6a5dd96d7964
  have hInt54 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt56 : (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanH0) - (((-q11EdgeS002G033082P08AtanDown) * q11EdgeS002G033082P08AtanP6) / (13 : Rat))) = q11EdgeS002G033082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt60 : (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) = (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G033082P08AtanDown * q11EdgeS002G033082P08AtanH0) + (((-q11EdgeS002G033082P08AtanDown) * q11EdgeS002G033082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G033082P08AtanUp - q11EdgeS002G033082P08AtanDown)) = q11EdgeS002G033082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_66520bd1ce8c0e66 : q11EdgeS002G033082P08AtanShifted.lo = N3.frac (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f69e2a617328d35 : q11EdgeS002G033082P08AtanShifted.hi = N3.frac (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanShifted_exact : atanS q11EdgeS002G033082P08AtanReduced = q11EdgeS002G033082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G033082P08AtanReduced q11EdgeS002G033082P08AtanRatio q11EdgeS002G033082P08AtanIndex q11EdgeS002G033082P08AtanSeries q11EdgeS002G033082P08AtanShifted
    q11EdgeS002G033082P08AtanIndex_exact q11EdgeS002G033082P08AtanRatio_exact q11EdgeS002G033082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G033082P08AtanSeries.lo = N3.frac (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_01ea456a1b2f87a8
  have hBridge9 : q11EdgeS002G033082P08AtanSeries.hi = N3.frac (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917) (((1001 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beab6a5dd96d7964
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-30315296910388557706586650215554080524747712375793348179725070883843397665318174805361584379377702731324364461537800549589604139509755682503723823748646595 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G033082P08AtanSeries.lo) = N3.frac (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1001 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt17 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((1001 * 2 ^ 507 : Nat) : Int) + (-30315296910007006799234812792048298984603664123226129740648244852423576683039691909038327708203985992307541550893893649848896038478585600991125186835609917 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311 : Int) * 1000000000000000000000 * ((1001 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G033082P08AtanSeries.hi) = N3.frac (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G033082P08AtanShifted.lo = N3.frac (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66520bd1ce8c0e66
  have hBridge21 : q11EdgeS002G033082P08AtanShifted.hi = N3.frac (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f69e2a617328d35
  have hInt22 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G033082P08AtanSeries.lo) = q11EdgeS002G033082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G033082P08AtanSeries.hi) = q11EdgeS002G033082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G033082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9878201f7fa24185 : q11EdgeS002G033082P08AtanPositive.lo = N3.frac (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_56e1e6f9f31de19c : q11EdgeS002G033082P08AtanPositive.hi = N3.frac (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G033082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G033082P08AtanPositive_exact : atanP q11EdgeS002G033082P08AtanMagnitude = q11EdgeS002G033082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G033082P08AtanMagnitude q11EdgeS002G033082P08AtanReduced q11EdgeS002G033082P08AtanShifted q11EdgeS002G033082P08AtanPositive
    q11EdgeS002G033082P08AtanReduced_exact q11EdgeS002G033082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P08AtanMagnitude = N3.frac (3121880201758843) (544568261718750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt7 : (1 : Int) * 544568261718750 < (3121880201758843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2577311940040092 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G033082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G033082P08AtanShifted.lo = N3.frac (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66520bd1ce8c0e66
  have hBridge24 : q11EdgeS002G033082P08AtanShifted.hi = N3.frac (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f69e2a617328d35
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (34538239060059490864008469486189242044159973003169456942864057418264389699586580313029912773343494521998977224782767760318909237011772233321544952496402462164841823601311 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P08AtanShifted.hi) = N3.frac (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) - (34538239059877553213237012096775973348716748958599739684683794921520885846278706964247325944489318467162231880895927991224649155167937301438144696241033711934875776712033 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) = (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P08AtanShifted.lo) = N3.frac (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G033082P08AtanPositive.lo = N3.frac (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9878201f7fa24185
  have hBridge46 : q11EdgeS002G033082P08AtanPositive.hi = N3.frac (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56e1e6f9f31de19c
  have hInt47 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G033082P08AtanShifted.hi) = q11EdgeS002G033082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) = (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G033082P08AtanShifted.lo) = q11EdgeS002G033082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G033082P08AtanValue_exact : atanI q11EdgeS002G033082P08AtanArgument = q11EdgeS002G033082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G033082P08AtanArgument q11EdgeS002G033082P08AtanMagnitude q11EdgeS002G033082P08AtanPositive q11EdgeS002G033082P08AtanValue
    q11EdgeS002G033082P08AtanMagnitude_exact q11EdgeS002G033082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P08AtanArgument = N3.frac (3121880201758843) (544568261718750) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (544568261718750 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 544568261718749 rfl
  have hInt7 : (0 : Int) * 544568261718750 ≤ (3121880201758843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3121880201758843 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G033082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G033082P08AtanPositive.lo = N3.frac (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9878201f7fa24185
  have hBridge10 : q11EdgeS002G033082P08AtanPositive.hi = N3.frac (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007) (((477313995361328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_56e1e6f9f31de19c
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1537224967923 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) ≤ (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13175226274566757450459646193738285337026565903819458532569739513478573296483664976814936841501683280094841333137630051376721162427023649189691113943172440225656428560384 rfl
  have hInt13 : (279607987318799245707890519064502468797439321890655501795848267976058217100878665626214417029443606056976131634780126857875388932743708661414563065876738598809074730925409 : Int) * 1099511627776 < ((1537224967923 : Int)+1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 186816472852876968860770998735731120874451625507869253276071291947961241779265799710572353345157866360288311182224163837797257951490901060672482721320827559774343571439615 rfl
  have hBridge14 : (rdn q11EdgeS002G033082P08AtanPositive.lo) = N3.frac (1537224967923) 1099511627776 := root129_rdn_cert (1537224967923 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1537224967925 : Int)-1) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) < (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13226090800055560779354026115413374140736508227863573824296323324924173640681028659909278951622996683058335604261493161076245657102053726438155856173771359772639003410431 rfl
  have hInt17 : (279607987318981183359661934949552956124438699159872566085085921429860164513229744132304202933676529435249813429600264375171564777164352562743833217701696972588351646991007 : Int) * 1099511627776 ≤ (1537224967925 : Int) * ((477313995361328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 186765608327388165531876618814056032070741683183825137984344708136515641435068436027478011235036552957324816911100300728097733456815870983424017979090228640227360996589568 rfl
  have hBridge18 : (rup q11EdgeS002G033082P08AtanPositive.hi) = N3.frac (1537224967925) 1099511627776 := root129_rup_cert (1537224967925 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G033082P08AtanValue.lo = N3.frac (1537224967923) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G033082P08AtanValue.hi = N3.frac (1537224967925) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1537224967923 : Int) * 1099511627776 = (1537224967923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G033082P08AtanPositive.lo) = q11EdgeS002G033082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1537224967925 : Int) * 1099511627776 = (1537224967925 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G033082P08AtanPositive.hi) = q11EdgeS002G033082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G033082P08 : EV := ⟨⟨((-765983446093 : Rat) / 1099511627776), ((-765983446065 : Rat) / 1099511627776)⟩, ⟨((315440152929 : Rat) / 2199023255552), ((19715009561 : Rat) / 137438953472)⟩, ⟨((1537224967923 : Rat) / 1099511627776), ((1537224967925 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G033082P08AtU_exact : edge q11EdgeS002G033082P08U q11EdgeS002G033082Y = q11EdgeS002G033082P08 := by
  refine q11Edge082_exact q11EdgeS002G033082P08U q11EdgeS002G033082Y q11EdgeS002G033082P08LogArgument q11EdgeS002G033082P08AtanArgument q11EdgeS002G033082P08LogValue q11EdgeS002G033082P08AtanValue q11EdgeS002G033082P08
    q11EdgeS002G033082P08LogArgument_exact q11EdgeS002G033082P08AtanArgument_exact q11EdgeS002G033082P08LogValue_exact q11EdgeS002G033082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G033082P08U = N3.frac (21853161412311901) (19218764272370000) := rfl
  have hBridge5 : q11EdgeS002G033082Y = N3.frac (3049582265625) (15375011417896) := rfl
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
  have hInt17 : 0 < (19218764272370000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19218764272369999 rfl
  have hInt18 : (0 : Int) * 19218764272370000 ≤ (21853161412311901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21853161412311901 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G033082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15375011417896 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15375011417895 rfl
  have hInt22 : (0 : Int) * 15375011417896 ≤ (3049582265625 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3049582265625 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G033082P08LogValue.lo = N3.frac (315440152929) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G033082P08LogValue.hi = N3.frac (19715009561) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (315440152929 : Int) * (2199023255552 : Int) = (315440152929 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.lo) = N3.frac (315440152929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (19715009561 : Int) * (137438953472 : Int) = (19715009561 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.hi) = N3.frac (19715009561) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G033082P08AtanValue.lo = N3.frac (1537224967923) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G033082P08AtanValue.hi = N3.frac (1537224967925) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((315440152929 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1883583102623 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1883583102623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (21853161412311901 : Int) * (-1883583102623 : Int) * (42262509577913541842698240000 : Int) = (-41162245575123671036967216323 : Int) * 19218764272370000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.lo) - (1 : Rat))) = N3.frac (-41162245575123671036967216323) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (3049582265625 : Int) * (1537224967923 : Int) * (16905003831165416737079296 : Int) = (4687894000453940290546875 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.lo) = N3.frac (4687894000453940290546875) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42262509577913541842698240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41162245575123671036967216323 : Int) * 16905003831165416737079296 + (4687894000453940290546875 : Int) * 42262509577913541842698240000) * (42262509577913541842698240000 : Int) = (-29442510573988820310600028823 : Int) * 42262509577913541842698240000 * 16905003831165416737079296 := rfl
  have hBridge57 : ((q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.lo)) = N3.frac (-29442510573988820310600028823) (42262509577913541842698240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((19715009561 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117723943911 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.hi) - (1 : Rat)) = N3.frac (-117723943911) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19218764272370000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2641406848619596365168640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (21853161412311901 : Int) * (-117723943911 : Int) * (2641406848619596365168640000 : Int) = (-2572640348381035778161784811 : Int) * 19218764272370000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2572640348381035778161784811) (2641406848619596365168640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15375011417896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (3049582265625 : Int) * (1537224967925 : Int) * (16905003831165416737079296 : Int) = (4687894000460039455078125 : Int) * 15375011417896 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.hi) = N3.frac (4687894000460039455078125) (16905003831165416737079296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2641406848619596365168640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (16905003831165416737079296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10565627394478385460674560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2572640348381035778161784811 : Int) * 16905003831165416737079296 + (4687894000460039455078125 : Int) * 2641406848619596365168640000) * (10565627394478385460674560000 : Int) = (-7360627643236618453223311119 : Int) * 2641406848619596365168640000 * 16905003831165416737079296 := rfl
  have hBridge77 : ((q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.hi)) = N3.frac (-7360627643236618453223311119) (10565627394478385460674560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42262509577913541842698240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-765983446093 : Int) * 42262509577913541842698240000 ≤ (-29442510573988820310600028823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10093756547339606256728932352 rfl
  have hInt80 : (-29442510573988820310600028823 : Int) * 1099511627776 < ((-765983446093 : Int)+1) * 42262509577913541842698240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32168753030573935585969307647 rfl
  have hBridge81 : (rdn ((q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.lo))) = N3.frac (-765983446093) 1099511627776 := root129_rdn_cert (-765983446093 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10565627394478385460674560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-765983446065 : Int)-1) * 10565627394478385460674560000 < (-7360627643236618453223311119 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3769523085968271258110918655 rfl
  have hInt84 : (-7360627643236618453223311119 : Int) * 1099511627776 ≤ (-765983446065 : Int) * 10565627394478385460674560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6796104308510114202563641344 rfl
  have hBridge85 : (rup ((q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.hi))) = N3.frac (-765983446065) 1099511627776 := root129_rup_cert (-765983446065 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G033082P08.g.lo = N3.frac (-765983446093) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-765983446093 : Int) * 1099511627776 = (-765983446093 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.lo))) = q11EdgeS002G033082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G033082P08.g.hi = N3.frac (-765983446065) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-765983446065 : Int) * 1099511627776 = (-765983446065 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G033082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G033082Y * q11EdgeS002G033082P08AtanValue.hi))) = q11EdgeS002G033082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G033082P08.l.lo = N3.frac (315440152929) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (315440152929 : Int) * 2199023255552 = (315440152929 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.lo) = q11EdgeS002G033082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G033082P08.l.hi = N3.frac (19715009561) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (19715009561 : Int) * 137438953472 = (19715009561 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G033082P08LogValue.hi) = q11EdgeS002G033082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G033082P08.a.lo = N3.frac (1537224967923) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1537224967923 : Int) * 1099511627776 = (1537224967923 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G033082P08AtanValue.lo = q11EdgeS002G033082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G033082P08.a.hi = N3.frac (1537224967925) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1537224967925 : Int) * 1099511627776 = (1537224967925 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G033082P08AtanValue.hi = q11EdgeS002G033082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G033082P08_exact : edge (q11EdgeS002G033082X - pinnedEdge 8) q11EdgeS002G033082Y = q11EdgeS002G033082P08 := by
  rw [q11EdgeS002G033082P08U_exact]
  exact q11EdgeS002G033082P08AtU_exact

end Li2Lean.P0.Q11Data
end
