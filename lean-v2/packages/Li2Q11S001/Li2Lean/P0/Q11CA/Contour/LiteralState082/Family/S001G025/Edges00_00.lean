/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082P00U : Rat := ((2694235319826069230079 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082P00LogArgument : Rat := ((7279618942669090993643973293285311838346241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082P00AtanArgument : Rat := ((2694235319826069230079 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082P00U_exact : q11EdgeS001G025082X - pinnedEdge 0 = q11EdgeS001G025082P00U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (8 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (2694235319826069230079 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 0) = N3.frac (2694235319826069230079) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P00U = N3.frac (2694235319826069230079) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2694235319826069230079 : Int) * 1253160120374639605000 = (2694235319826069230079 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 0) = q11EdgeS001G025082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P00LogArgument_exact : q11EdgeS001G025082P00U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P00LogArgument := by
  have hBridge1 : q11EdgeS001G025082P00U = N3.frac (2694235319826069230079) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2694235319826069230079 : Int) * (2694235319826069230079 : Int) * (1570410287297381224857460033634556025000000 : Int) = (7258903958598281552918348293285311838346241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082P00U * q11EdgeS001G025082P00U) = N3.frac (7258903958598281552918348293285311838346241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00U ^ 2) = (q11EdgeS001G025082P00U * q11EdgeS001G025082P00U) := pow_two q11EdgeS001G025082P00U
  have hBridge8 : (q11EdgeS001G025082P00U ^ 2) = N3.frac (7258903958598281552918348293285311838346241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7258903958598281552918348293285311838346241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (7279618942669090993643973293285311838346241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P00U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (7279618942669090993643973293285311838346241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P00LogArgument = N3.frac (7279618942669090993643973293285311838346241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7279618942669090993643973293285311838346241 : Int) * 1570410287297381224857460033634556025000000 = (7279618942669090993643973293285311838346241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082P00U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P00AtanArgument_exact : q11EdgeS001G025082P00U / q11EdgeS001G025082Y = q11EdgeS001G025082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P00U = N3.frac (2694235319826069230079) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2694235319826069230079 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (2694235319826069230079 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P00U / q11EdgeS001G025082Y) = N3.frac (2694235319826069230079) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P00AtanArgument = N3.frac (2694235319826069230079) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2694235319826069230079 : Int) * 143927009525000000000 = (2694235319826069230079 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P00U / q11EdgeS001G025082Y) = q11EdgeS001G025082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P00LogK : Int := 2
def q11EdgeS001G025082P00LogDown : Rat := ((318548349195 : Rat) / 274877906944)
def q11EdgeS001G025082P00LogUp : Rat := ((1274193396781 : Rat) / 1099511627776)
def q11EdgeS001G025082P00LogY : Rat := ((43670442251 : Rat) / 593426256139)
theorem q11EdgeS001G025082P00LogK_exact : logRed q11EdgeS001G025082P00LogArgument = q11EdgeS001G025082P00LogK := by
  have hBridge1 : q11EdgeS001G025082P00LogArgument = N3.frac (7279618942669090993643973293285311838346241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (752495700167207629259965658897465793527361 : Int) * 7279618942669090993643973293285311838346241 + (-3488185219826520741419312024690825397973289 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P00LogArgument.num = (7279618942669090993643973293285311838346241 : Int) ∧ q11EdgeS001G025082P00LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (752495700167207629259965658897465793527361) (-3488185219826520741419312024690825397973289) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7279618942669090993643973293285311838346241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7279618942669090993643973293285311838346241 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7279618942669090993643973293285311838346241 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7279618942669090993643973293285311838346241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (7279618942669090993643973293285311838346241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P00LogArgument / pow2z (2 : Int)) = N3.frac (7279618942669090993643973293285311838346241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6281641149189524899429840134538224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6281641149189524899429840134538224099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7279618942669090993643973293285311838346241 : Int) * 3 ≤ (4 : Int) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3287707768750826616787440658296960884961277 rfl
  have hBridge42 : (q11EdgeS001G025082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6281641149189524899429840134538224100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6281641149189524899429840134538224099999999 rfl
  have hInt45 : (2 : Int) * 6281641149189524899429840134538224100000000 ≤ (7279618942669090993643973293285311838346241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9275574529628223182072239610779487315038723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7279618942669090993643973293285311838346241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G025082P00LogDown_exact : rdn (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK) = q11EdgeS001G025082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogArgument = N3.frac (7279618942669090993643973293285311838346241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7279618942669090993643973293285311838346241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (7279618942669090993643973293285311838346241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK) = N3.frac (7279618942669090993643973293285311838346241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6281641149189524899429840134538224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274193396780 : Int) * 6281641149189524899429840134538224100000000 ≤ (7279618942669090993643973293285311838346241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4272784944850459192772707443980019800790016 rfl
  have hInt18 : (7279618942669090993643973293285311838346241 : Int) * 1099511627776 < ((1274193396780 : Int)+1) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2008856204339065706657132690558204299209983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK)) = N3.frac (1274193396780) 1099511627776 := root129_rdn_cert (1274193396780 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P00LogDown = N3.frac (318548349195) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274193396780 : Int) * 274877906944 = (318548349195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK)) = q11EdgeS001G025082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P00LogUp_exact : rup (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK) = q11EdgeS001G025082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogArgument = N3.frac (7279618942669090993643973293285311838346241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7279618942669090993643973293285311838346241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (7279618942669090993643973293285311838346241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK) = N3.frac (7279618942669090993643973293285311838346241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6281641149189524899429840134538224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274193396781 : Int)-1) * 6281641149189524899429840134538224100000000 < (7279618942669090993643973293285311838346241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4272784944850459192772707443980019800790015 rfl
  have hInt18 : (7279618942669090993643973293285311838346241 : Int) * 1099511627776 ≤ (1274193396781 : Int) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2008856204339065706657132690558204299209984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK)) = N3.frac (1274193396781) 1099511627776 := root129_rup_cert (1274193396781 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P00LogUp = N3.frac (1274193396781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274193396781 : Int) * 1099511627776 = (1274193396781 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P00LogArgument / pow2z q11EdgeS001G025082P00LogK)) = q11EdgeS001G025082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P00LogY_exact : logCoordinate q11EdgeS001G025082P00LogDown = q11EdgeS001G025082P00LogY := by
  have hBridge1 : q11EdgeS001G025082P00LogDown = N3.frac (318548349195) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((318548349195 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (43670442251 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P00LogDown - (1 : Rat)) = N3.frac (43670442251) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((318548349195 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (593426256139 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P00LogDown + (1 : Rat)) = N3.frac (593426256139) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43670442251 : Int) * 274877906944 * (593426256139 : Int) = (43670442251 : Int) * 274877906944 * (593426256139 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P00LogDown - (1 : Rat)) / (q11EdgeS001G025082P00LogDown + (1 : Rat))) = N3.frac (43670442251) (593426256139) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P00LogDown = ((q11EdgeS001G025082P00LogDown - (1 : Rat)) / (q11EdgeS001G025082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P00LogDown = N3.frac (43670442251) (593426256139) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt23 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43670442251 : Int) * 593426256139 = (43670442251 : Int) * 593426256139 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P00LogDown = q11EdgeS001G025082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P00LogH0 : Rat := ((18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788 : Rat) / 18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465)
def q11EdgeS001G025082P00LogH1 : Rat := ((17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323 : Rat) / 53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665)
def q11EdgeS001G025082P00LogH2 : Rat := ((30382085141410701636205667725663375499250806606891955733042683374885596768 : Rat) / 151322596813006651913215481609528709361689823815076191018065462883582362865)
def q11EdgeS001G025082P00LogH3 : Rat := ((12329223935414396032448519186928210601760187291839 : Rat) / 85940972865067664680757172621912308422158495829413)
def q11EdgeS001G025082P00LogH4 : Rat := ((3890865903964231720583540 : Rat) / 34863317426039853483544779)
def q11EdgeS001G025082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P00LogP1 : Rat := ((1907107526397925947001 : Rat) / 352154721475150035187321)
def q11EdgeS001G025082P00LogP2 : Rat := ((3637059117243615812790913518348642660894001 : Rat) / 124012947857240497374829974923394384447559157041)
def q11EdgeS001G025082P00LogP3 : Rat := ((6936262816449496285553945146384078101072391615870719857204841001 : Rat) / 43671745111978831720985708978218963740747423900454889182702875291077161)
def q11EdgeS001G025082P00LogP4 : Rat := ((13228199022324909914972463117578732571373438570683928110114286417006285374164557788001 : Rat) / 15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681)
def q11EdgeS001G025082P00LogP5 : Rat := ((25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001 : Rat) / 5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601)
def q11EdgeS001G025082P00LogP6 : Rat := ((48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001 : Rat) / 1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921)
theorem q11EdgeS001G025082P00LogH6_exact : hsum (q11EdgeS001G025082P00LogY ^ 2) 6 0 = q11EdgeS001G025082P00LogH6 := by
  have hBridge1 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt2 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge6 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge8 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P00LogH5_exact : hsum (q11EdgeS001G025082P00LogY ^ 2) 5 1 = q11EdgeS001G025082P00LogH5 := by
  have hBridge1 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt2 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge6 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge8 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1907107526397925947001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 352154721475150035187321 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH6)) = q11EdgeS001G025082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 5 0 q11EdgeS001G025082P00LogH6 q11EdgeS001G025082P00LogH5 q11EdgeS001G025082P00LogH6_exact hBridge32
theorem q11EdgeS001G025082P00LogH4_exact : hsum (q11EdgeS001G025082P00LogY ^ 2) 4 2 = q11EdgeS001G025082P00LogH4 := by
  have hBridge1 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt2 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge6 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge8 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogH4 = N3.frac (3890865903964231720583540) (34863317426039853483544779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3873701936226650387060531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1907107526397925947001 : Int) * (1 : Int) * (3873701936226650387060531 : Int) = (1907107526397925947001 : Int) * 352154721475150035187321 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH5) = N3.frac (1907107526397925947001) (3873701936226650387060531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3873701936226650387060531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34863317426039853483544779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3873701936226650387060531 + (1907107526397925947001 : Int) * 9) * (34863317426039853483544779 : Int) = (3890865903964231720583540 : Int) * 9 * 3873701936226650387060531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH5)) = N3.frac (3890865903964231720583540) (34863317426039853483544779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34863317426039853483544779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34863317426039853483544779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3890865903964231720583540 : Int) * 34863317426039853483544779 = (3890865903964231720583540 : Int) * 34863317426039853483544779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH5)) = q11EdgeS001G025082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 4 1 q11EdgeS001G025082P00LogH5 q11EdgeS001G025082P00LogH4 q11EdgeS001G025082P00LogH5_exact hBridge32
theorem q11EdgeS001G025082P00LogH3_exact : hsum (q11EdgeS001G025082P00LogY ^ 2) 3 3 = q11EdgeS001G025082P00LogH3 := by
  have hBridge1 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt2 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge6 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge8 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogH3 = N3.frac (12329223935414396032448519186928210601760187291839) (85940972865067664680757172621912308422158495829413) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P00LogH4 = N3.frac (3890865903964231720583540) (34863317426039853483544779) := rfl
  have hInt19 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34863317426039853483544779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12277281837866809240108167517416044060308356547059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1907107526397925947001 : Int) * (3890865903964231720583540 : Int) * (12277281837866809240108167517416044060308356547059 : Int) = (7420299649655256048621667073166648778832963540 : Int) * 352154721475150035187321 * 34863317426039853483544779 := rfl
  have hBridge23 : ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH4) = N3.frac (7420299649655256048621667073166648778832963540) (12277281837866809240108167517416044060308356547059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12277281837866809240108167517416044060308356547059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85940972865067664680757172621912308422158495829413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12277281837866809240108167517416044060308356547059 + (7420299649655256048621667073166648778832963540 : Int) * 7) * (85940972865067664680757172621912308422158495829413 : Int) = (12329223935414396032448519186928210601760187291839 : Int) * 7 * 12277281837866809240108167517416044060308356547059 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH4)) = N3.frac (12329223935414396032448519186928210601760187291839) (85940972865067664680757172621912308422158495829413) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85940972865067664680757172621912308422158495829413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85940972865067664680757172621912308422158495829413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12329223935414396032448519186928210601760187291839 : Int) * 85940972865067664680757172621912308422158495829413 = (12329223935414396032448519186928210601760187291839 : Int) * 85940972865067664680757172621912308422158495829413 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH4)) = q11EdgeS001G025082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 3 2 q11EdgeS001G025082P00LogH4 q11EdgeS001G025082P00LogH3 q11EdgeS001G025082P00LogH4_exact hBridge32
theorem q11EdgeS001G025082P00LogH2_exact : hsum (q11EdgeS001G025082P00LogY ^ 2) 2 4 = q11EdgeS001G025082P00LogH2 := by
  have hBridge1 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt2 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge6 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge8 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogH2 = N3.frac (30382085141410701636205667725663375499250806606891955733042683374885596768) (151322596813006651913215481609528709361689823815076191018065462883582362865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P00LogH3 = N3.frac (12329223935414396032448519186928210601760187291839) (85940972865067664680757172621912308422158495829413) := rfl
  have hInt19 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85940972865067664680757172621912308422158495829413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30264519362601330382643096321905741872337964763015238203613092576716472573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1907107526397925947001 : Int) * (12329223935414396032448519186928210601760187291839 : Int) * (30264519362601330382643096321905741872337964763015238203613092576716472573 : Int) = (23513155761874250712514280751526725382568368775343505885918159633824839 : Int) * 352154721475150035187321 * 85940972865067664680757172621912308422158495829413 := rfl
  have hBridge23 : ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH3) = N3.frac (23513155761874250712514280751526725382568368775343505885918159633824839) (30264519362601330382643096321905741872337964763015238203613092576716472573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30264519362601330382643096321905741872337964763015238203613092576716472573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (151322596813006651913215481609528709361689823815076191018065462883582362865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 30264519362601330382643096321905741872337964763015238203613092576716472573 + (23513155761874250712514280751526725382568368775343505885918159633824839 : Int) * 5) * (151322596813006651913215481609528709361689823815076191018065462883582362865 : Int) = (30382085141410701636205667725663375499250806606891955733042683374885596768 : Int) * 5 * 30264519362601330382643096321905741872337964763015238203613092576716472573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH3)) = N3.frac (30382085141410701636205667725663375499250806606891955733042683374885596768) (151322596813006651913215481609528709361689823815076191018065462883582362865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (151322596813006651913215481609528709361689823815076191018065462883582362865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (151322596813006651913215481609528709361689823815076191018065462883582362865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30382085141410701636205667725663375499250806606891955733042683374885596768 : Int) * 151322596813006651913215481609528709361689823815076191018065462883582362865 = (30382085141410701636205667725663375499250806606891955733042683374885596768 : Int) * 151322596813006651913215481609528709361689823815076191018065462883582362865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH3)) = q11EdgeS001G025082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 2 3 q11EdgeS001G025082P00LogH3 q11EdgeS001G025082P00LogH2 q11EdgeS001G025082P00LogH3_exact hBridge32
theorem q11EdgeS001G025082P00LogH1_exact : hsum (q11EdgeS001G025082P00LogY ^ 2) 1 5 = q11EdgeS001G025082P00LogH1 := by
  have hBridge1 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt2 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge6 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge8 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogH1 = N3.frac (17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323) (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P00LogH2 = N3.frac (30382085141410701636205667725663375499250806606891955733042683374885596768) (151322596813006651913215481609528709361689823815076191018065462883582362865) := rfl
  have hInt19 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (151322596813006651913215481609528709361689823815076191018065462883582362865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1907107526397925947001 : Int) * (30382085141410701636205667725663375499250806606891955733042683374885596768 : Int) * (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) = (57941903240846943349109207453130927275323361208055810632405137361839381914359625761941424892768 : Int) * 352154721475150035187321 * 151322596813006651913215481609528709361689823815076191018065462883582362865 := rfl
  have hBridge23 : ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH2) = N3.frac (57941903240846943349109207453130927275323361208055810632405137361839381914359625761941424892768) (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 + (57941903240846943349109207453130927275323361208055810632405137361839381914359625761941424892768 : Int) * 3) * (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) = (17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323 : Int) * 3 * 53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH2)) = N3.frac (17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323) (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323 : Int) * 53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 = (17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323 : Int) * 53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH2)) = q11EdgeS001G025082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 1 4 q11EdgeS001G025082P00LogH2 q11EdgeS001G025082P00LogH1 q11EdgeS001G025082P00LogH2_exact hBridge32
theorem q11EdgeS001G025082P00LogH0_exact : hsum (q11EdgeS001G025082P00LogY ^ 2) 0 6 = q11EdgeS001G025082P00LogH0 := by
  have hBridge1 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt2 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge6 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge8 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P00LogH0 = N3.frac (18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788) (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P00LogH1 = N3.frac (17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323) (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665) := rfl
  have hInt19 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1907107526397925947001 : Int) * (17820930881101108235342247010283326153642265965017251294941716543451232706702771918596268781304323 : Int) * (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) = (33986431410765145479863302287241494318834051278586302173925594210216228025583547110691928544283452427020552893750185323 : Int) * 352154721475150035187321 * 53288966933580783875979413408490585679100827811427586452927934218268179974365236878502982069234665 := rfl
  have hBridge23 : ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH1) = N3.frac (33986431410765145479863302287241494318834051278586302173925594210216228025583547110691928544283452427020552893750185323) (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 + (33986431410765145479863302287241494318834051278586302173925594210216228025583547110691928544283452427020552893750185323 : Int) * 1) * (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) = (18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788 : Int) * 1 * 18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH1)) = N3.frac (18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788) (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788 : Int) * 18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 = (18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788 : Int) * 18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P00LogY ^ 2) * q11EdgeS001G025082P00LogH1)) = q11EdgeS001G025082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 0 5 q11EdgeS001G025082P00LogH1 q11EdgeS001G025082P00LogH0 q11EdgeS001G025082P00LogH1_exact hBridge32
theorem q11EdgeS001G025082P00LogP0_exact : (q11EdgeS001G025082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P00LogP0 := by
  have hBridge1 : q11EdgeS001G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P00LogP1_exact : (q11EdgeS001G025082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P00LogP1 := by
  have hBridge1 : q11EdgeS001G025082P00LogP1 = N3.frac (1907107526397925947001) (352154721475150035187321) := rfl
  have hBridge2 : q11EdgeS001G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt4 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge8 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge10 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1907107526397925947001 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 1 * 352154721475150035187321 := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogP0 * (q11EdgeS001G025082P00LogY ^ 2)) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1907107526397925947001 : Int) * 352154721475150035187321 = (1907107526397925947001 : Int) * 352154721475150035187321 := rfl
  have hBridge19 : (q11EdgeS001G025082P00LogP0 * (q11EdgeS001G025082P00LogY ^ 2)) = q11EdgeS001G025082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 0 q11EdgeS001G025082P00LogP0 q11EdgeS001G025082P00LogP1 q11EdgeS001G025082P00LogP0_exact hBridge19
theorem q11EdgeS001G025082P00LogP2_exact : (q11EdgeS001G025082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P00LogP2 := by
  have hBridge1 : q11EdgeS001G025082P00LogP2 = N3.frac (3637059117243615812790913518348642660894001) (124012947857240497374829974923394384447559157041) := rfl
  have hBridge2 : q11EdgeS001G025082P00LogP1 = N3.frac (1907107526397925947001) (352154721475150035187321) := rfl
  have hBridge3 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt4 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge8 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge10 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge9.trans hBridge8
  have hInt11 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124012947857240497374829974923394384447559157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1907107526397925947001 : Int) * (1907107526397925947001 : Int) * (124012947857240497374829974923394384447559157041 : Int) = (3637059117243615812790913518348642660894001 : Int) * 352154721475150035187321 * 352154721475150035187321 := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogP1 * (q11EdgeS001G025082P00LogY ^ 2)) = N3.frac (3637059117243615812790913518348642660894001) (124012947857240497374829974923394384447559157041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124012947857240497374829974923394384447559157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124012947857240497374829974923394384447559157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3637059117243615812790913518348642660894001 : Int) * 124012947857240497374829974923394384447559157041 = (3637059117243615812790913518348642660894001 : Int) * 124012947857240497374829974923394384447559157041 := rfl
  have hBridge19 : (q11EdgeS001G025082P00LogP1 * (q11EdgeS001G025082P00LogY ^ 2)) = q11EdgeS001G025082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 1 q11EdgeS001G025082P00LogP1 q11EdgeS001G025082P00LogP2 q11EdgeS001G025082P00LogP1_exact hBridge19
theorem q11EdgeS001G025082P00LogP3_exact : (q11EdgeS001G025082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P00LogP3 := by
  have hBridge1 : q11EdgeS001G025082P00LogP3 = N3.frac (6936262816449496285553945146384078101072391615870719857204841001) (43671745111978831720985708978218963740747423900454889182702875291077161) := rfl
  have hBridge2 : q11EdgeS001G025082P00LogP2 = N3.frac (3637059117243615812790913518348642660894001) (124012947857240497374829974923394384447559157041) := rfl
  have hBridge3 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt4 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge8 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge10 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge9.trans hBridge8
  have hInt11 : (124012947857240497374829974923394384447559157041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43671745111978831720985708978218963740747423900454889182702875291077161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3637059117243615812790913518348642660894001 : Int) * (1907107526397925947001 : Int) * (43671745111978831720985708978218963740747423900454889182702875291077161 : Int) = (6936262816449496285553945146384078101072391615870719857204841001 : Int) * 124012947857240497374829974923394384447559157041 * 352154721475150035187321 := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogP2 * (q11EdgeS001G025082P00LogY ^ 2)) = N3.frac (6936262816449496285553945146384078101072391615870719857204841001) (43671745111978831720985708978218963740747423900454889182702875291077161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43671745111978831720985708978218963740747423900454889182702875291077161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43671745111978831720985708978218963740747423900454889182702875291077161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6936262816449496285553945146384078101072391615870719857204841001 : Int) * 43671745111978831720985708978218963740747423900454889182702875291077161 = (6936262816449496285553945146384078101072391615870719857204841001 : Int) * 43671745111978831720985708978218963740747423900454889182702875291077161 := rfl
  have hBridge19 : (q11EdgeS001G025082P00LogP2 * (q11EdgeS001G025082P00LogY ^ 2)) = q11EdgeS001G025082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 2 q11EdgeS001G025082P00LogP2 q11EdgeS001G025082P00LogP3 q11EdgeS001G025082P00LogP2_exact hBridge19
theorem q11EdgeS001G025082P00LogP4_exact : (q11EdgeS001G025082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P00LogP4 := by
  have hBridge1 : q11EdgeS001G025082P00LogP4 = N3.frac (13228199022324909914972463117578732571373438570683928110114286417006285374164557788001) (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681) := rfl
  have hBridge2 : q11EdgeS001G025082P00LogP3 = N3.frac (6936262816449496285553945146384078101072391615870719857204841001) (43671745111978831720985708978218963740747423900454889182702875291077161) := rfl
  have hBridge3 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt4 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge8 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge10 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge9.trans hBridge8
  have hInt11 : (43671745111978831720985708978218963740747423900454889182702875291077161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6936262816449496285553945146384078101072391615870719857204841001 : Int) * (1907107526397925947001 : Int) * (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 : Int) = (13228199022324909914972463117578732571373438570683928110114286417006285374164557788001 : Int) * 43671745111978831720985708978218963740747423900454889182702875291077161 * 352154721475150035187321 := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogP3 * (q11EdgeS001G025082P00LogY ^ 2)) = N3.frac (13228199022324909914972463117578732571373438570683928110114286417006285374164557788001) (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13228199022324909914972463117578732571373438570683928110114286417006285374164557788001 : Int) * 15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 = (13228199022324909914972463117578732571373438570683928110114286417006285374164557788001 : Int) * 15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 := rfl
  have hBridge19 : (q11EdgeS001G025082P00LogP3 * (q11EdgeS001G025082P00LogY ^ 2)) = q11EdgeS001G025082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 3 q11EdgeS001G025082P00LogP3 q11EdgeS001G025082P00LogP4 q11EdgeS001G025082P00LogP3_exact hBridge19
theorem q11EdgeS001G025082P00LogP5_exact : (q11EdgeS001G025082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P00LogP5 := by
  have hBridge1 : q11EdgeS001G025082P00LogP5 = N3.frac (25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001) (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601) := rfl
  have hBridge2 : q11EdgeS001G025082P00LogP4 = N3.frac (13228199022324909914972463117578732571373438570683928110114286417006285374164557788001) (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681) := rfl
  have hBridge3 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt4 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge8 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge10 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge9.trans hBridge8
  have hInt11 : (15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13228199022324909914972463117578732571373438570683928110114286417006285374164557788001 : Int) * (1907107526397925947001 : Int) * (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 : Int) = (25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001 : Int) * 15379211236242650469258127967818350845339344245722247172562174377566574307176114539250499875681 * 352154721475150035187321 := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogP4 * (q11EdgeS001G025082P00LogY ^ 2)) = N3.frac (25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001) (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001 : Int) * 5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 = (25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001 : Int) * 5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 := rfl
  have hBridge19 : (q11EdgeS001G025082P00LogP4 * (q11EdgeS001G025082P00LogY ^ 2)) = q11EdgeS001G025082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 4 q11EdgeS001G025082P00LogP4 q11EdgeS001G025082P00LogP5 q11EdgeS001G025082P00LogP4_exact hBridge19
theorem q11EdgeS001G025082P00LogP6_exact : (q11EdgeS001G025082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P00LogP6 := by
  have hBridge1 : q11EdgeS001G025082P00LogP6 = N3.frac (48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001) (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921) := rfl
  have hBridge2 : q11EdgeS001G025082P00LogP5 = N3.frac (25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001) (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601) := rfl
  have hBridge3 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hInt4 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge8 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge10 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge9.trans hBridge8
  have hInt11 : (5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25227597916165521339192346612919255559307678823291101632499014315460092855199531418842306872526687719735001 : Int) * (1907107526397925947001 : Int) * (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 : Int) = (48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001 : Int) * 5415861849406528424356052998434343777115860990040243700478457020859810891857752976898783173114398081305265686047440601 * 352154721475150035187321 := rfl
  have hBridge15 : (q11EdgeS001G025082P00LogP5 * (q11EdgeS001G025082P00LogY ^ 2)) = N3.frac (48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001) (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001 : Int) * 1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 = (48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001 : Int) * 1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 := rfl
  have hBridge19 : (q11EdgeS001G025082P00LogP5 * (q11EdgeS001G025082P00LogY ^ 2)) = q11EdgeS001G025082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00LogY ^ 2) 5 q11EdgeS001G025082P00LogP5 q11EdgeS001G025082P00LogP6 q11EdgeS001G025082P00LogP5_exact hBridge19
def q11EdgeS001G025082P00LogPositive : QI := ⟨((210795840825 : Rat) / 137438953472), ((843183363301 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P00LogPositive_exact : logPos q11EdgeS001G025082P00LogArgument q11EdgeS001G025082P00LogK = q11EdgeS001G025082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P00LogArgument q11EdgeS001G025082P00LogK q11EdgeS001G025082P00LogDown q11EdgeS001G025082P00LogUp q11EdgeS001G025082P00LogY q11EdgeS001G025082P00LogH0 q11EdgeS001G025082P00LogP6 q11EdgeS001G025082P00LogPositive
    q11EdgeS001G025082P00LogDown_exact q11EdgeS001G025082P00LogUp_exact q11EdgeS001G025082P00LogY_exact q11EdgeS001G025082P00LogH0_exact q11EdgeS001G025082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P00LogDown = N3.frac (318548349195) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G025082P00LogUp = N3.frac (1274193396781) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P00LogY = N3.frac (43670442251) (593426256139) := rfl
  have hBridge7 : q11EdgeS001G025082P00LogH0 = N3.frac (18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788) (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465) := rfl
  have hBridge8 : q11EdgeS001G025082P00LogP6 = N3.frac (48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001) (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (318548349195 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318548349194 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (593426256139 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593426256138 rfl
  have hInt15 : (0 : Int) * 593426256139 ≤ (43670442251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43670442251 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G025082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43670442251 : Int) * (18799947739604386135873586941862242682025292381768030724331779171489460968312697612064975623385672804149766155048131867788 : Int) * (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 : Int) = (821002032084211330332972517980822763442732886679391031024924662872615130871818201977709118820786749294403596029183754857668621110788 : Int) * 593426256139 * 18765961308193620990393723639575001187706458330489444422157853577279244740287114064954283694841389351722745602154381682465 := rfl
  have hBridge21 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0) = N3.frac (821002032084211330332972517980822763442732886679391031024924662872615130871818201977709118820786749294403596029183754857668621110788) (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (821002032084211330332972517980822763442732886679391031024924662872615130871818201977709118820786749294403596029183754857668621110788 : Int) * (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 : Int) = (1642004064168422660665945035961645526885465773358782062049849325745230261743636403955418237641573498588807192058367509715337242221576 : Int) * 1 * 11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) = N3.frac (1642004064168422660665945035961645526885465773358782062049849325745230261743636403955418237641573498588807192058367509715337242221576) (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1131795208224070157251575839454072751510898781034527839608709148331068518985090060089959663697443458694772769866068454343039588300864499528919577404745019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43670442251 : Int) * (48111741858859898599037942272661909369910343183074726027859021341204388586488367804976289150451446923492031933238873549690682001 : Int) * (1131795208224070157251575839454072751510898781034527839608709148331068518985090060089959663697443458694772769866068454343039588300864499528919577404745019 : Int) = (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251 : Int) * 593426256139 * 1907221321125646981172856815878813515295055806240759058259875240897574745159788094230783611636092718953365423608002037007151407801663655819921 := rfl
  have hBridge31 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) = N3.frac (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251) (1131795208224070157251575839454072751510898781034527839608709148331068518985090060089959663697443458694772769866068454343039588300864499528919577404745019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (593426256139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43670442251 : Int) * (43670442251 : Int) * (352154721475150035187321 : Int) = (1907107526397925947001 : Int) * 593426256139 * 593426256139 := rfl
  have hBridge36 : (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) = N3.frac (1907107526397925947001) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G025082P00LogY ^ 2) = (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogY) := pow_two q11EdgeS001G025082P00LogY
  have hBridge38 : (q11EdgeS001G025082P00LogY ^ 2) = N3.frac (1907107526397925947001) (352154721475150035187321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 352154721475150035187321 - (1907107526397925947001 : Int) * 1) * (352154721475150035187321 : Int) = (350247613948752109240320 : Int) * 1 * 352154721475150035187321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2)) = N3.frac (350247613948752109240320) (352154721475150035187321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1131795208224070157251575839454072751510898781034527839608709148331068518985090060089959663697443458694772769866068454343039588300864499528919577404745019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (352154721475150035187321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1125665927461047519820947541908846552307609013364489770815446508149646464426017131575867295223556647773170907810154806311643930569714735200891774152212480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (350247613948752109240320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251 : Int) * 352154721475150035187321 * (1125665927461047519820947541908846552307609013364489770815446508149646464426017131575867295223556647773170907810154806311643930569714735200891774152212480 : Int) = (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251 : Int) * 1131795208224070157251575839454072751510898781034527839608709148331068518985090060089959663697443458694772769866068454343039588300864499528919577404745019 * (350247613948752109240320 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))) = N3.frac (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251) (1125665927461047519820947541908846552307609013364489770815446508149646464426017131575867295223556647773170907810154806311643930569714735200891774152212480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1125665927461047519820947541908846552307609013364489770815446508149646464426017131575867295223556647773170907810154806311643930569714735200891774152212480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251 : Int) * (562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 : Int) = (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251 : Int) * 1 * 1125665927461047519820947541908846552307609013364489770815446508149646464426017131575867295223556647773170907810154806311643930569714735200891774152212480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2)))) = N3.frac (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251) (562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G025082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G025082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G025082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G025082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1274193396781 : Int) * 274877906944 - (318548349195 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G025082P00LogUp - q11EdgeS001G025082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274193396780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (318548349195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1274193396780 : Int) = (1 : Int) * 1099511627776 * (318548349195 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G025082P00LogUp - q11EdgeS001G025082P00LogDown) / q11EdgeS001G025082P00LogDown) = N3.frac (1) (1274193396780) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1642004064168422660665945035961645526885465773358782062049849325745230261743636403955418237641573498588807192058367509715337242221576 : Int) * 562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 - (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251 : Int) * 11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635) * (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 : Int) = (19170266852304304192709566696233595543867225951763508577642026877873699791877630611318240299616891582090898721024578225497155358706858021092425521613236163 : Int) * 11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 * 562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) = N3.frac (19170266852304304192709566696233595543867225951763508577642026877873699791877630611318240299616891582090898721024578225497155358706858021092425521613236163) (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G025082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((19170266852304304192709566696233595543867225951763508577642026877873699791877630611318240299616891582090898721024578225497155358706858021092425521613236163 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440) * (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 : Int) = (19017078085588565461853572722459465033832359310142275909328252806640730705197170502364356995357023338261697054570901810305517384770609096244139165288004904127896317746771 : Int) * 130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) + ((q11EdgeS001G025082P00LogK : Rat) * L2.lo)) = N3.frac (19017078085588565461853572722459465033832359310142275909328252806640730705197170502364356995357023338261697054570901810305517384770609096244139165288004904127896317746771) (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (26002882924350197707863888218094355358305768208719713705836814338256833328240995739402534519664158563560247970414576025798974796160410383140599982916108288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1642004064168422660665945035961645526885465773358782062049849325745230261743636403955418237641573498588807192058367509715337242221576 : Int) * 562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 + (2101061044442360594469002262176153609186065439024056343617264008650442818554003785110464665769067763451750395799156114740058307237475624251 : Int) * 11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635) * (26002882924350197707863888218094355358305768208719713705836814338256833328240995739402534519664158563560247970414576025798974796160410383140599982916108288 : Int) = (3834053370461054976582419813365648044582470266946190507974971198380890193569925423180082449873122523353296806066258586836002913766373585606073847070328025 : Int) * 11136214161970671249251272702996413971917121959173559358899251264040970519978089483510670239220217630414049192616401894519644854902635 * 562832963730523759910473770954423276153804506682244885407723254074823232213008565787933647611778323886585453905077403155821965284857367600445887076106240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) = N3.frac (3834053370461054976582419813365648044582470266946190507974971198380890193569925423180082449873122523353296806066258586836002913766373585606073847070328025) (26002882924350197707863888218094355358305768208719713705836814338256833328240995739402534519664158563560247970414576025798974796160410383140599982916108288) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (26002882924350197707863888218094355358305768208719713705836814338256833328240995739402534519664158563560247970414576025798974796160410383140599982916108288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274193396780 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3834053370461054976582419813365648044582470266946190507974971198380890193569925423180082449873122523353296806066258586836002913766373585606073847070328025 : Int) * 1274193396780 + (1 : Int) * 26002882924350197707863888218094355358305768208719713705836814338256833328240995739402534519664158563560247970414576025798974796160410383140599982916108288) * (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 : Int) = (19170266852407311524249520037338537141836611855722230409180656279124476590757238058166878401831190984648065537029172307451956223893530469430564398208653373 : Int) * 26002882924350197707863888218094355358305768208719713705836814338256833328240995739402534519664158563560247970414576025798974796160410383140599982916108288 * 1274193396780 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) + ((q11EdgeS001G025082P00LogUp - q11EdgeS001G025082P00LogDown) / q11EdgeS001G025082P00LogDown)) = N3.frac (19170266852407311524249520037338537141836611855722230409180656279124476590757238058166878401831190984648065537029172307451956223893530469430564398208653373) (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G025082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((19170266852407311524249520037338537141836611855722230409180656279124476590757238058166878401831190984648065537029172307451956223893530469430564398208653373 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440) * (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 : Int) = (19017078085598389006527490699825764050312616800885881082927656863508136971975923362455681461632878341613975970090734008218725711576755547106654483639466439947084054241709 : Int) * 130014414621750988539319441090471776791528841043598568529184071691284166641204978697012672598320792817801239852072880128994873980802051915702999914580541440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) + ((q11EdgeS001G025082P00LogUp - q11EdgeS001G025082P00LogDown) / q11EdgeS001G025082P00LogDown)) + ((q11EdgeS001G025082P00LogK : Rat) * L2.hi)) = N3.frac (19017078085598389006527490699825764050312616800885881082927656863508136971975923362455681461632878341613975970090734008218725711576755547106654483639466439947084054241709) (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686366726600 : Int) * 12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 ≤ (19017078085588565461853572722459465033832359310142275909328252806640730705197170502364356995357023338261697054570901810305517384770609096244139165288004904127896317746771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12327934018460936839277743816751470621142906351462522667782072500769537467194592820526173440366231019619975272647290807952348839391280162690438634734102016308698777911296 rfl
  have hInt114 : (19017078085588565461853572722459465033832359310142275909328252806640730705197170502364356995357023338261697054570901810305517384770609096244139165288004904127896317746771 : Int) * 1099511627776 < ((1686366726600 : Int)+1) * 12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71206780274776026486820801404178258054103788345995601678993906556604523581943996739591997553461288596237939563639074955029736963895991990099534609897983691301222088703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) + ((q11EdgeS001G025082P00LogK : Rat) * L2.lo))) = N3.frac (1686366726600) 1099511627776 := root129_rdn_cert (1686366726600 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686366726602 : Int)-1) * 12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 < (19017078085598389006527490699825764050312616800885881082927656863508136971975923362455681461632878341613975970090734008218725711576755547106654483639466439947084054241709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10729894814675034399042136213551585557064473298589819908140941878453264726645807934000159384464665873778451198363838702268429652725520870360218582598139783994939942109183 rfl
  have hInt118 : (19017078085598389006527490699825764050312616800885881082927656863508136971975923362455681461632878341613975970090734008218725711576755547106654483639466439947084054241709 : Int) * 1099511627776 ≤ (1686366726602 : Int) * 12399140798735712865764564618155648879197010139808518269461066407326141990776536817265765437919692308216213212210929882907378576355176154680538169344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1669245984060678466722428404604063322132536841218698361320124528872877264130728883265606053455026434437762013847091180638948923629655284320319586745860216005060057890816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) + ((q11EdgeS001G025082P00LogUp - q11EdgeS001G025082P00LogDown) / q11EdgeS001G025082P00LogDown)) + ((q11EdgeS001G025082P00LogK : Rat) * L2.hi))) = N3.frac (1686366726602) 1099511627776 := root129_rup_cert (1686366726602 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G025082P00LogPositive.lo = N3.frac (210795840825) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G025082P00LogPositive.hi = N3.frac (843183363301) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686366726600 : Int) * 137438953472 = (210795840825 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) + ((q11EdgeS001G025082P00LogK : Rat) * L2.lo))) = q11EdgeS001G025082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686366726602 : Int) * 549755813888 = (843183363301 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P00LogY * q11EdgeS001G025082P00LogP6) / ((1 : Rat) - (q11EdgeS001G025082P00LogY ^ 2))))) + ((q11EdgeS001G025082P00LogUp - q11EdgeS001G025082P00LogDown) / q11EdgeS001G025082P00LogDown)) + ((q11EdgeS001G025082P00LogK : Rat) * L2.hi))) = q11EdgeS001G025082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G025082P00LogValue : QI := ⟨((210795840825 : Rat) / 137438953472), ((843183363301 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P00LogValue_exact : logI q11EdgeS001G025082P00LogArgument = q11EdgeS001G025082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P00LogArgument q11EdgeS001G025082P00LogK q11EdgeS001G025082P00LogPositive q11EdgeS001G025082P00LogValue q11EdgeS001G025082P00LogK_exact q11EdgeS001G025082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P00LogArgument = N3.frac (7279618942669090993643973293285311838346241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (7279618942669090993643973293285311838346241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7279618942669090993643973293285311838346240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P00LogPositive.lo = N3.frac (210795840825) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G025082P00LogPositive.hi = N3.frac (843183363301) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G025082P00LogValue.lo = N3.frac (210795840825) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G025082P00LogValue.hi = N3.frac (843183363301) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (210795840825 : Int) * 137438953472 = (210795840825 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G025082P00LogPositive.lo = q11EdgeS001G025082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (843183363301 : Int) * 549755813888 = (843183363301 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G025082P00LogPositive.hi = q11EdgeS001G025082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P00AtanMagnitude : Rat := ((2694235319826069230079 : Rat) / 143927009525000000000)
def q11EdgeS001G025082P00AtanReduced : Rat := ((143927009525000000000 : Rat) / 2694235319826069230079)
def q11EdgeS001G025082P00AtanRatio : Rat := ((143927009525000000000 : Rat) / 2694235319826069230079)
def q11EdgeS001G025082P00AtanDown : Rat := ((58736302415 : Rat) / 1099511627776)
def q11EdgeS001G025082P00AtanUp : Rat := ((3671018901 : Rat) / 68719476736)
def q11EdgeS001G025082P00AtanIndex : Nat := 0
theorem q11EdgeS001G025082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P00AtanArgument = q11EdgeS001G025082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P00AtanArgument = N3.frac (2694235319826069230079) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (2694235319826069230079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694235319826069230079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P00AtanMagnitude = N3.frac (2694235319826069230079) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694235319826069230079 : Int) * 143927009525000000000 = (2694235319826069230079 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082P00AtanArgument = q11EdgeS001G025082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P00AtanMagnitude = q11EdgeS001G025082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P00AtanMagnitude = N3.frac (2694235319826069230079) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (2694235319826069230079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2550308310301069230078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (2694235319826069230079 : Int) = (143927009525000000000 : Int) * 1 * (2694235319826069230079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P00AtanMagnitude) = N3.frac (143927009525000000000) (2694235319826069230079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P00AtanReduced = N3.frac (143927009525000000000) (2694235319826069230079) := rfl
  have hInt14 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 2694235319826069230079 = (143927009525000000000 : Int) * 2694235319826069230079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P00AtanMagnitude) = q11EdgeS001G025082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P00AtanIndex_exact : atIdx q11EdgeS001G025082P00AtanReduced = q11EdgeS001G025082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P00AtanReduced = N3.frac (143927009525000000000) (2694235319826069230079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2694235319826069230079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2694235319826069230078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 2694235319826069230079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1542819243626069230078 rfl
  have hBridge13 : q11EdgeS001G025082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P00AtanIndex]
theorem q11EdgeS001G025082P00AtanRatio_exact : (q11EdgeS001G025082P00AtanReduced - (q11EdgeS001G025082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P00AtanReduced * ((q11EdgeS001G025082P00AtanIndex : Rat) / 4)) = q11EdgeS001G025082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P00AtanReduced = N3.frac (143927009525000000000) (2694235319826069230079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 2694235319826069230079) * (2694235319826069230079 : Int) = (143927009525000000000 : Int) * 2694235319826069230079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P00AtanReduced - ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (2694235319826069230079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2694235319826069230079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P00AtanReduced * ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P00AtanReduced * ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (2694235319826069230079 : Int) = (143927009525000000000 : Int) * 2694235319826069230079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P00AtanReduced - ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P00AtanReduced * ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (2694235319826069230079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P00AtanRatio = N3.frac (143927009525000000000) (2694235319826069230079) := rfl
  have hInt35 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2694235319826069230079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 2694235319826069230079 = (143927009525000000000 : Int) * 2694235319826069230079 := rfl
  have hBridge38 : ((q11EdgeS001G025082P00AtanReduced - ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P00AtanReduced * ((q11EdgeS001G025082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P00AtanDown_exact : rdn q11EdgeS001G025082P00AtanRatio = q11EdgeS001G025082P00AtanDown := by
  have hBridge1 : q11EdgeS001G025082P00AtanRatio = N3.frac (143927009525000000000) (2694235319826069230079) := rfl
  have hInt2 : 0 < (2694235319826069230079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58736302415 : Int) * 2694235319826069230079 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1286359067753641659215 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((58736302415 : Int)+1) * 2694235319826069230079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1407876252072427570863 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P00AtanRatio) = N3.frac (58736302415) 1099511627776 := root129_rdn_cert (58736302415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58736302415 : Int) * 1099511627776 = (58736302415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P00AtanRatio) = q11EdgeS001G025082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P00AtanUp_exact : rup q11EdgeS001G025082P00AtanRatio = q11EdgeS001G025082P00AtanUp := by
  have hBridge1 : q11EdgeS001G025082P00AtanRatio = N3.frac (143927009525000000000) (2694235319826069230079) := rfl
  have hInt2 : 0 < (2694235319826069230079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58736302416 : Int)-1) * 2694235319826069230079 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1286359067753641659214 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (58736302416 : Int) * 2694235319826069230079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1407876252072427570864 rfl
  have hBridge5 : (rup q11EdgeS001G025082P00AtanRatio) = N3.frac (58736302416) 1099511627776 := root129_rup_cert (58736302416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P00AtanUp = N3.frac (3671018901) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58736302416 : Int) * 68719476736 = (3671018901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P00AtanRatio) = q11EdgeS001G025082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P00AtanH0 : Rat := ((255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS001G025082P00AtanH1 : Rat := ((70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953 : Rat) / (99 * 2 ^ 320))
def q11EdgeS001G025082P00AtanH2 : Rat := ((174562099583490361303615858664915266696455199114115037546261910715843323699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G025082P00AtanH3 : Rat := ((144368265143438524811820001789049457538693312380799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G025082P00AtanH4 : Rat := ((13267134436768443908277911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P00AtanP1 : Rat := ((3449953221386334832225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082P00AtanP2 : Rat := ((11902177229753949038787521296040318898450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082P00AtanP3 : Rat := ((41061954675300719167004070209811569786906256786681544021821390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082P00AtanP4 : Rat := ((141661822808473388604134986631255930209803197588753410416821382797592271811025562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082P00AtanP5 : Rat := ((488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082P00AtanP6 : Rat := ((1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082P00AtanH6_exact : hsum (-q11EdgeS001G025082P00AtanDown ^ 2) 6 0 = q11EdgeS001G025082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge8 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (-3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P00AtanH5_exact : hsum (-q11EdgeS001G025082P00AtanDown ^ 2) 5 1 = q11EdgeS001G025082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge8 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (-3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3449953221386334832225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH6)) = q11EdgeS001G025082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P00AtanDown ^ 2) 5 0 q11EdgeS001G025082P00AtanH6 q11EdgeS001G025082P00AtanH5 q11EdgeS001G025082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4f408c832033ce53 : q11EdgeS001G025082P00AtanH4 = N3.frac (13267134436768443908277911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanH4_exact : hsum (-q11EdgeS001G025082P00AtanDown ^ 2) 4 2 = q11EdgeS001G025082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge8 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (-3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P00AtanH4 = N3.frac (13267134436768443908277911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f408c832033ce53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3449953221386334832225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3449953221386334832225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH5) = N3.frac (-3449953221386334832225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3449953221386334832225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267134436768443908277911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH5)) = N3.frac (13267134436768443908277911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267134436768443908277911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267134436768443908277911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH5)) = q11EdgeS001G025082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P00AtanDown ^ 2) 4 1 q11EdgeS001G025082P00AtanH5 q11EdgeS001G025082P00AtanH4 q11EdgeS001G025082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7fd584b7002fd8f7 : q11EdgeS001G025082P00AtanH3 = N3.frac (144368265143438524811820001789049457538693312380799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanH3_exact : hsum (-q11EdgeS001G025082P00AtanDown ^ 2) 3 3 = q11EdgeS001G025082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge8 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (-3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P00AtanH3 = N3.frac (144368265143438524811820001789049457538693312380799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fd584b7002fd8f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P00AtanH4 = N3.frac (13267134436768443908277911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4f408c832033ce53
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3449953221386334832225 : Int) * (13267134436768443908277911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-45770993188694870049256664266080201034858481975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH4) = N3.frac (-45770993188694870049256664266080201034858481975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-45770993188694870049256664266080201034858481975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144368265143438524811820001789049457538693312380799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH4)) = N3.frac (144368265143438524811820001789049457538693312380799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144368265143438524811820001789049457538693312380799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144368265143438524811820001789049457538693312380799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH4)) = q11EdgeS001G025082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P00AtanDown ^ 2) 3 2 q11EdgeS001G025082P00AtanH4 q11EdgeS001G025082P00AtanH3 q11EdgeS001G025082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8b806b3691e2ad11 : q11EdgeS001G025082P00AtanH2 = N3.frac (174562099583490361303615858664915266696455199114115037546261910715843323699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanH2_exact : hsum (-q11EdgeS001G025082P00AtanDown ^ 2) 2 4 = q11EdgeS001G025082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge8 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (-3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P00AtanH2 = N3.frac (174562099583490361303615858664915266696455199114115037546261910715843323699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b806b3691e2ad11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P00AtanH3 = N3.frac (144368265143438524811820001789049457538693312380799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7fd584b7002fd8f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3449953221386334832225 : Int) * (144368265143438524811820001789049457538693312380799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-71151965913937465026118781726733274093141335314247861555420642425206825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH3) = N3.frac (-71151965913937465026118781726733274093141335314247861555420642425206825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-71151965913937465026118781726733274093141335314247861555420642425206825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174562099583490361303615858664915266696455199114115037546261910715843323699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH3)) = N3.frac (174562099583490361303615858664915266696455199114115037546261910715843323699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174562099583490361303615858664915266696455199114115037546261910715843323699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174562099583490361303615858664915266696455199114115037546261910715843323699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH3)) = q11EdgeS001G025082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P00AtanDown ^ 2) 2 3 q11EdgeS001G025082P00AtanH3 q11EdgeS001G025082P00AtanH2 q11EdgeS001G025082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe060891c6ce62bd : q11EdgeS001G025082P00AtanH1 = N3.frac (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanH1_exact : hsum (-q11EdgeS001G025082P00AtanDown ^ 2) 1 5 = q11EdgeS001G025082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge8 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (-3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P00AtanH1 = N3.frac (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe060891c6ce62bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P00AtanH2 = N3.frac (174562099583490361303615858664915266696455199114115037546261910715843323699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8b806b3691e2ad11
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3449953221386334832225 : Int) * (174562099583490361303615858664915266696455199114115037546261910715843323699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-120446215558004949971458956332368449814933799103790733939848563408704552255804788917927906280055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH2) = N3.frac (-120446215558004949971458956332368449814933799103790733939848563408704552255804788917927906280055) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-120446215558004949971458956332368449814933799103790733939848563408704552255804788917927906280055 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH2)) = N3.frac (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH2)) = q11EdgeS001G025082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P00AtanDown ^ 2) 1 4 q11EdgeS001G025082P00AtanH2 q11EdgeS001G025082P00AtanH1 q11EdgeS001G025082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7947bf5877109cf9 : q11EdgeS001G025082P00AtanH0 = N3.frac (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanH0_exact : hsum (-q11EdgeS001G025082P00AtanDown ^ 2) 0 6 = q11EdgeS001G025082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge8 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (-3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P00AtanH0 = N3.frac (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7947bf5877109cf9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P00AtanH1 = N3.frac (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe060891c6ce62bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3449953221386334832225 : Int) * (70367125969832027769064257347262851332074315438665750674312524494724546398505333361839820962626953 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-242763292919320024836555175650755370394232942391346982897456075905830556123173034947813834771192259572686134882517960425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH1) = N3.frac (-242763292919320024836555175650755370394232942391346982897456075905830556123173034947813834771192259572686134882517960425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-242763292919320024836555175650755370394232942391346982897456075905830556123173034947813834771192259572686134882517960425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH1)) = N3.frac (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P00AtanDown ^ 2)) * q11EdgeS001G025082P00AtanH1)) = q11EdgeS001G025082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P00AtanDown ^ 2) 0 5 q11EdgeS001G025082P00AtanH1 q11EdgeS001G025082P00AtanH0 q11EdgeS001G025082P00AtanH1_exact hBridge33
theorem q11EdgeS001G025082P00AtanP0_exact : (q11EdgeS001G025082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5eab6774122493e8 : q11EdgeS001G025082P00AtanP1 = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanP1_exact : (q11EdgeS001G025082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P00AtanP1 = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5eab6774122493e8
  have hBridge2 : q11EdgeS001G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge10 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3449953221386334832225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00AtanP0 * (q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3449953221386334832225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3449953221386334832225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P00AtanP0 * (q11EdgeS001G025082P00AtanDown ^ 2)) = q11EdgeS001G025082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00AtanDown ^ 2) 0 q11EdgeS001G025082P00AtanP0 q11EdgeS001G025082P00AtanP1 q11EdgeS001G025082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_158e19ef4b53323f : q11EdgeS001G025082P00AtanP2 = N3.frac (11902177229753949038787521296040318898450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanP2_exact : (q11EdgeS001G025082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P00AtanP2 = N3.frac (11902177229753949038787521296040318898450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_158e19ef4b53323f
  have hBridge2 : q11EdgeS001G025082P00AtanP1 = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5eab6774122493e8
  have hBridge3 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge10 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3449953221386334832225 : Int) * (3449953221386334832225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11902177229753949038787521296040318898450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00AtanP1 * (q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (11902177229753949038787521296040318898450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11902177229753949038787521296040318898450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11902177229753949038787521296040318898450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P00AtanP1 * (q11EdgeS001G025082P00AtanDown ^ 2)) = q11EdgeS001G025082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00AtanDown ^ 2) 1 q11EdgeS001G025082P00AtanP1 q11EdgeS001G025082P00AtanP2 q11EdgeS001G025082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31ca63217a465c29 : q11EdgeS001G025082P00AtanP3 = N3.frac (41061954675300719167004070209811569786906256786681544021821390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanP3_exact : (q11EdgeS001G025082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P00AtanP3 = N3.frac (41061954675300719167004070209811569786906256786681544021821390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31ca63217a465c29
  have hBridge2 : q11EdgeS001G025082P00AtanP2 = N3.frac (11902177229753949038787521296040318898450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_158e19ef4b53323f
  have hBridge3 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge10 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11902177229753949038787521296040318898450625 : Int) * (3449953221386334832225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (41061954675300719167004070209811569786906256786681544021821390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00AtanP2 * (q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (41061954675300719167004070209811569786906256786681544021821390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (41061954675300719167004070209811569786906256786681544021821390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (41061954675300719167004070209811569786906256786681544021821390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P00AtanP2 * (q11EdgeS001G025082P00AtanDown ^ 2)) = q11EdgeS001G025082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00AtanDown ^ 2) 2 q11EdgeS001G025082P00AtanP2 q11EdgeS001G025082P00AtanP3 q11EdgeS001G025082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a72b554c88448189 : q11EdgeS001G025082P00AtanP4 = N3.frac (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanP4_exact : (q11EdgeS001G025082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P00AtanP4 = N3.frac (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a72b554c88448189
  have hBridge2 : q11EdgeS001G025082P00AtanP3 = N3.frac (41061954675300719167004070209811569786906256786681544021821390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31ca63217a465c29
  have hBridge3 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge10 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (41061954675300719167004070209811569786906256786681544021821390625 : Int) * (3449953221386334832225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00AtanP3 * (q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P00AtanP3 * (q11EdgeS001G025082P00AtanDown ^ 2)) = q11EdgeS001G025082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00AtanDown ^ 2) 3 q11EdgeS001G025082P00AtanP3 q11EdgeS001G025082P00AtanP4 q11EdgeS001G025082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b300f3e22a2a767a : q11EdgeS001G025082P00AtanP5 = N3.frac (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanP5_exact : (q11EdgeS001G025082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P00AtanP5 = N3.frac (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b300f3e22a2a767a
  have hBridge2 : q11EdgeS001G025082P00AtanP4 = N3.frac (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a72b554c88448189
  have hBridge3 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge10 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141661822808473388604134986631255930209803197588753410416821382797592271811025562890625 : Int) * (3449953221386334832225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00AtanP4 * (q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P00AtanP4 * (q11EdgeS001G025082P00AtanDown ^ 2)) = q11EdgeS001G025082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00AtanDown ^ 2) 4 q11EdgeS001G025082P00AtanP4 q11EdgeS001G025082P00AtanP5 q11EdgeS001G025082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ba1f139be31f470b : q11EdgeS001G025082P00AtanP6 = N3.frac (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanP6_exact : (q11EdgeS001G025082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P00AtanP6 = N3.frac (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ba1f139be31f470b
  have hBridge2 : q11EdgeS001G025082P00AtanP5 = N3.frac (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b300f3e22a2a767a
  have hBridge3 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58736302415 : Int) * (58736302415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3449953221386334832225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P00AtanDown ^ 2) = (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanDown) := pow_two q11EdgeS001G025082P00AtanDown
  have hBridge10 : (q11EdgeS001G025082P00AtanDown ^ 2) = N3.frac (3449953221386334832225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (488726661945552929655019435942049052704100625036059889032967455524506705420055455471918947197660795400390625 : Int) * (3449953221386334832225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P00AtanP5 * (q11EdgeS001G025082P00AtanDown ^ 2)) = N3.frac (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P00AtanP5 * (q11EdgeS001G025082P00AtanDown ^ 2)) = q11EdgeS001G025082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P00AtanDown ^ 2) 5 q11EdgeS001G025082P00AtanP5 q11EdgeS001G025082P00AtanP6 q11EdgeS001G025082P00AtanP5_exact hBridge19
def q11EdgeS001G025082P00AtanSeries : QI := ⟨((235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Rat) / (1287 * 2 ^ 520)), ((235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G025082P00AtanShifted : QI := ⟨((235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Rat) / (1287 * 2 ^ 520)), ((235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS001G025082P00AtanPositive : QI := ⟨((639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651 : Rat) / (122737884521484375 * 2 ^ 520)), ((639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G025082P00AtanValue : QI := ⟨((417107075223 : Rat) / 274877906944), ((834214150447 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_92a3e92f826a702a : q11EdgeS001G025082P00AtanSeries.lo = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_958ab7b0bb2a940e : q11EdgeS001G025082P00AtanSeries.hi = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanSeries_exact : atser q11EdgeS001G025082P00AtanRatio = q11EdgeS001G025082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P00AtanRatio q11EdgeS001G025082P00AtanDown q11EdgeS001G025082P00AtanUp q11EdgeS001G025082P00AtanH0 q11EdgeS001G025082P00AtanP6 q11EdgeS001G025082P00AtanSeries
    q11EdgeS001G025082P00AtanDown_exact q11EdgeS001G025082P00AtanUp_exact q11EdgeS001G025082P00AtanH0_exact q11EdgeS001G025082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P00AtanDown = N3.frac (58736302415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P00AtanUp = N3.frac (3671018901) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G025082P00AtanH0 = N3.frac (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7947bf5877109cf9
  have hBridge7 : q11EdgeS001G025082P00AtanP6 = N3.frac (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ba1f139be31f470b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58736302415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58736302415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (58736302415 : Int) * (255399974637684630351099442852647420188246640547701780787337820221618284023544105233387076139962453052581727890419483883799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (15001250147102374503699664503131109155546430907817613029559111011303873851100249545078807458909465509241680265874918786607036783074585 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanH0) = N3.frac (15001250147102374503699664503131109155546430907817613029559111011303873851100249545078807458909465509241680265874918786607036783074585) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58736302415 : Int) * (1686084121756450589235940205009004459630296366850426952861012480179549752223963924018313469475438549421406538680423088808837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (99034346872616562786367127668265983738928746499402458575111378498915227745165063851189741941377230053564657730591725584424304468460693359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanP6) = N3.frac (99034346872616562786367127668265983738928746499402458575111378498915227745165063851189741941377230053564657730591725584424304468460693359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (99034346872616562786367127668265983738928746499402458575111378498915227745165063851189741941377230053564657730591725584424304468460693359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (99034346872616562786367127668265983738928746499402458575111378498915227745165063851189741941377230053564657730591725584424304468460693359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanP6) / (13 : Rat)) = N3.frac (99034346872616562786367127668265983738928746499402458575111378498915227745165063851189741941377230053564657730591725584424304468460693359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((15001250147102374503699664503131109155546430907817613029559111011303873851100249545078807458909465509241680265874918786607036783074585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (99034346872616562786367127668265983738928746499402458575111378498915227745165063851189741941377230053564657730591725584424304468460693359375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanH0) - ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanP6) / (13 : Rat))) = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((15001250147102374503699664503131109155546430907817613029559111011303873851100249545078807458909465509241680265874918786607036783074585 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (99034346872616562786367127668265983738928746499402458575111378498915227745165063851189741941377230053564657730591725584424304468460693359375 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (235760182181287599230055839963049535470657123153042475826061715201116641218690375946727725486694998166305470809796638903781000411751292062794519539083128358605 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanH0) + ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanP6) / (13 : Rat))) = N3.frac (235760182181287599230055839963049535470657123153042475826061715201116641218690375946727725486694998166305470809796638903781000411751292062794519539083128358605) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3671018901 : Int) * 1099511627776 - (58736302415 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082P00AtanUp - q11EdgeS001G025082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((235760182181287599230055839963049535470657123153042475826061715201116641218690375946727725486694998166305470809796638903781000411751292062794519539083128358605 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanH0) + ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P00AtanUp - q11EdgeS001G025082P00AtanDown)) = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P00AtanSeries.lo = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92a3e92f826a702a
  have hBridge52 : q11EdgeS001G025082P00AtanSeries.hi = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958ab7b0bb2a940e
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanH0) - ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanP6) / (13 : Rat))) = q11EdgeS001G025082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanH0) + ((q11EdgeS001G025082P00AtanDown * q11EdgeS001G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P00AtanUp - q11EdgeS001G025082P00AtanDown)) = q11EdgeS001G025082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d1ac77e058fd7be5 : q11EdgeS001G025082P00AtanShifted.lo = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_30ed211bbbb64e7f : q11EdgeS001G025082P00AtanShifted.hi = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanShifted_exact : atanS q11EdgeS001G025082P00AtanReduced = q11EdgeS001G025082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P00AtanReduced q11EdgeS001G025082P00AtanRatio q11EdgeS001G025082P00AtanIndex q11EdgeS001G025082P00AtanSeries q11EdgeS001G025082P00AtanShifted
    q11EdgeS001G025082P00AtanIndex_exact q11EdgeS001G025082P00AtanRatio_exact q11EdgeS001G025082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P00AtanSeries.lo = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92a3e92f826a702a
  have hBridge5 : q11EdgeS001G025082P00AtanSeries.hi = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_958ab7b0bb2a940e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P00AtanSeries.lo) = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P00AtanSeries.hi) = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P00AtanShifted.lo = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1ac77e058fd7be5
  have hBridge17 : q11EdgeS001G025082P00AtanShifted.hi = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30ed211bbbb64e7f
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P00AtanSeries.lo) = q11EdgeS001G025082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P00AtanSeries.hi) = q11EdgeS001G025082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_03fca44dff88a0b3 : q11EdgeS001G025082P00AtanPositive.lo = N3.frac (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_daab24ae67174157 : q11EdgeS001G025082P00AtanPositive.hi = N3.frac (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P00AtanPositive_exact : atanP q11EdgeS001G025082P00AtanMagnitude = q11EdgeS001G025082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P00AtanMagnitude q11EdgeS001G025082P00AtanReduced q11EdgeS001G025082P00AtanShifted q11EdgeS001G025082P00AtanPositive
    q11EdgeS001G025082P00AtanReduced_exact q11EdgeS001G025082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P00AtanMagnitude = N3.frac (2694235319826069230079) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (2694235319826069230079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2550308310301069230078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P00AtanShifted.lo = N3.frac (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1ac77e058fd7be5
  have hBridge24 : q11EdgeS001G025082P00AtanShifted.hi = N3.frac (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_30ed211bbbb64e7f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (235760182185305289614312521964837651105400928188540921635671533072272376225728229374588763839789832120948184976679336164134250735417733607493763562272323815117 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P00AtanShifted.hi) = N3.frac (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (235760182181287579621255159184970103769965844836377695518169908319429843346637433161512631944012355630736566417105088297978769754589626346782234783865843202355 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P00AtanShifted.lo) = N3.frac (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P00AtanPositive.lo = N3.frac (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03fca44dff88a0b3
  have hBridge46 : q11EdgeS001G025082P00AtanPositive.hi = N3.frac (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daab24ae67174157
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P00AtanShifted.hi) = q11EdgeS001G025082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P00AtanShifted.lo) = q11EdgeS001G025082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P00AtanValue_exact : atanI q11EdgeS001G025082P00AtanArgument = q11EdgeS001G025082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P00AtanArgument q11EdgeS001G025082P00AtanMagnitude q11EdgeS001G025082P00AtanPositive q11EdgeS001G025082P00AtanValue
    q11EdgeS001G025082P00AtanMagnitude_exact q11EdgeS001G025082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P00AtanArgument = N3.frac (2694235319826069230079) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (2694235319826069230079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694235319826069230079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P00AtanPositive.lo = N3.frac (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03fca44dff88a0b3
  have hBridge10 : q11EdgeS001G025082P00AtanPositive.hi = N3.frac (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_daab24ae67174157
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1668428300892 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 280617810472459944488382756089346987428389465061753942670267691501348134783601580296255194576805647979705898357196201058435816933747765145546080329410601828587535535676850176 rfl
  have hInt13 : (639269670612161514151252793586067643124834706269443800698386297913145688963653807429576898759462974195457866997831811353133900022668619811122651027632986077371034436717843651 : Int) * 1099511627776 < ((1668428300892 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140667560763773514182314757892365023461892366263988495736231907572624284813680034917221666305538217045613217890020780080450443983707684940417301171342089371412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P00AtanPositive.lo) = N3.frac (1668428300892) 1099511627776 := root129_rdn_cert (1668428300892 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1668428300894 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 280619868920279030674762071458617996402641793620669948449255950770195756959145759487136608154717742433082448420943467208967452726505130459586545809312185443696921888300204031 rfl
  have hInt17 : (639269670612544672836473974430502169958692180517682136192815507892303481821187975901199901487768736947792075887163865290740228210871496562206594277792780781257920741194263357 : Int) * 1099511627776 ≤ (1668428300894 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140665502315954427995935442523094014487640037705072489957243648303776662638135855726340252727626122592236667826273513929918808190950319626376835691440505756303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G025082P00AtanPositive.hi) = N3.frac (1668428300894) 1099511627776 := root129_rup_cert (1668428300894 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P00AtanValue.lo = N3.frac (417107075223) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G025082P00AtanValue.hi = N3.frac (834214150447) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668428300892 : Int) * 274877906944 = (417107075223 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P00AtanPositive.lo) = q11EdgeS001G025082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668428300894 : Int) * 549755813888 = (834214150447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P00AtanPositive.hi) = q11EdgeS001G025082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P00 : EV := ⟨⟨((-359472632701 : Rat) / 1099511627776), ((-179736316349 : Rat) / 549755813888)⟩, ⟨((210795840825 : Rat) / 274877906944), ((843183363301 : Rat) / 1099511627776)⟩, ⟨((417107075223 : Rat) / 274877906944), ((834214150447 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G025082P00AtU_exact : edge q11EdgeS001G025082P00U q11EdgeS001G025082Y = q11EdgeS001G025082P00 := by
  refine q11Edge082_exact q11EdgeS001G025082P00U q11EdgeS001G025082Y q11EdgeS001G025082P00LogArgument q11EdgeS001G025082P00AtanArgument q11EdgeS001G025082P00LogValue q11EdgeS001G025082P00AtanValue q11EdgeS001G025082P00
    q11EdgeS001G025082P00LogArgument_exact q11EdgeS001G025082P00AtanArgument_exact q11EdgeS001G025082P00LogValue_exact q11EdgeS001G025082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P00U = N3.frac (2694235319826069230079) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (2694235319826069230079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2694235319826069230079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P00LogValue.lo = N3.frac (210795840825) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G025082P00LogValue.hi = N3.frac (843183363301) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (210795840825 : Int) * (274877906944 : Int) = (210795840825 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.lo) = N3.frac (210795840825) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (843183363301 : Int) * (1099511627776 : Int) = (843183363301 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.hi) = N3.frac (843183363301) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P00AtanValue.lo = N3.frac (417107075223) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G025082P00AtanValue.hi = N3.frac (834214150447) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((210795840825 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-64082066119 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.lo) - (1 : Rat)) = N3.frac (-64082066119) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2694235319826069230079 : Int) * (-64082066119 : Int) * (344466030954272023760726917120000 : Int) = (-172652165905239279981793901593401 : Int) * 1253160120374639605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.lo) - (1 : Rat))) = N3.frac (-172652165905239279981793901593401) (344466030954272023760726917120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (417107075223 : Int) * (1076456346732100074252271616 : Int) = (187603043714267539059609375 : Int) * 250632024074927921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.lo) = N3.frac (187603043714267539059609375) (1076456346732100074252271616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-172652165905239279981793901593401 : Int) * 1076456346732100074252271616 + (187603043714267539059609375 : Int) * 344466030954272023760726917120000) * (344466030954272023760726917120000 : Int) = (-112619191916673667482718901593401 : Int) * 344466030954272023760726917120000 * 1076456346732100074252271616 := rfl
  have hBridge57 : ((q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.lo)) = N3.frac (-112619191916673667482718901593401) (344466030954272023760726917120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((843183363301 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256328264475 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.hi) - (1 : Rat)) = N3.frac (-256328264475) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55114564952683523801716306739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2694235319826069230079 : Int) * (-256328264475 : Int) * (55114564952683523801716306739200 : Int) = (-27624346544730515384293981485741 : Int) * 1253160120374639605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.hi) - (1 : Rat))) = N3.frac (-27624346544730515384293981485741) (55114564952683523801716306739200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (834214150447 : Int) * (2152912693464200148504543232 : Int) = (375206087428984850023984375 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.hi) = N3.frac (375206087428984850023984375) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55114564952683523801716306739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55114564952683523801716306739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-27624346544730515384293981485741 : Int) * 2152912693464200148504543232 + (375206087428984850023984375 : Int) * 55114564952683523801716306739200) * (55114564952683523801716306739200 : Int) = (-18019070706548503223679981485741 : Int) * 55114564952683523801716306739200 * 2152912693464200148504543232 := rfl
  have hBridge77 : ((q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.hi)) = N3.frac (-18019070706548503223679981485741) (55114564952683523801716306739200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344466030954272023760726917120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-359472632701 : Int) * 344466030954272023760726917120000 ≤ (-112619191916673667482718901593401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76718234859711945438735131213824 rfl
  have hInt80 : (-112619191916673667482718901593401 : Int) * 1099511627776 < ((-359472632701 : Int)+1) * 344466030954272023760726917120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267747796094560078321991785906175 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.lo))) = N3.frac (-359472632701) 1099511627776 := root129_rdn_cert (-359472632701 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55114564952683523801716306739200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-359472632698 : Int)-1) * 55114564952683523801716306739200 < (-18019070706548503223679981485741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33199463798630165966630141558783 rfl
  have hInt84 : (-18019070706548503223679981485741 : Int) * 1099511627776 ≤ (-359472632698 : Int) * 55114564952683523801716306739200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21915101154053357835086165180416 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.hi))) = N3.frac (-359472632698) 1099511627776 := root129_rup_cert (-359472632698 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P00.g.lo = N3.frac (-359472632701) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-359472632701 : Int) * 1099511627776 = (-359472632701 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.lo))) = q11EdgeS001G025082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P00.g.hi = N3.frac (-179736316349) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-359472632698 : Int) * 549755813888 = (-179736316349 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P00AtanValue.hi))) = q11EdgeS001G025082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P00.l.lo = N3.frac (210795840825) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (210795840825 : Int) * 274877906944 = (210795840825 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.lo) = q11EdgeS001G025082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P00.l.hi = N3.frac (843183363301) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (843183363301 : Int) * 1099511627776 = (843183363301 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P00LogValue.hi) = q11EdgeS001G025082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P00.a.lo = N3.frac (417107075223) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (417107075223 : Int) * 274877906944 = (417107075223 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G025082P00AtanValue.lo = q11EdgeS001G025082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P00.a.hi = N3.frac (834214150447) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (834214150447 : Int) * 549755813888 = (834214150447 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G025082P00AtanValue.hi = q11EdgeS001G025082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P00_exact : edge (q11EdgeS001G025082X - pinnedEdge 0) q11EdgeS001G025082Y = q11EdgeS001G025082P00 := by
  rw [q11EdgeS001G025082P00U_exact]
  exact q11EdgeS001G025082P00AtU_exact

end Li2Lean.P0.Q11Data
end
