/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082E0U : Rat := ((12029057832680844688081 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082E0LogArgument : Rat := ((145211848175481790973358749690072114183462561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082E0AtanArgument : Rat := ((255937400695337121023 : Rat) / 15248297050000000000)
theorem q11EdgeS002G001082E0U_exact : q11EdgeS002G001082X = q11EdgeS002G001082E0U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082E0U = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029057832680844688081 : Int) * 5019588331019675845000 = (12029057832680844688081 : Int) * 5019588331019675845000 := rfl
  have hBridge6 : q11EdgeS002G001082X = q11EdgeS002G001082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G001082E0LogArgument_exact : q11EdgeS002G001082E0U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082E0LogArgument := by
  have hBridge1 : q11EdgeS002G001082E0U = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029057832680844688081 : Int) * (12029057832680844688081 : Int) * (25196267012908894844929516528876464025000000 : Int) = (144698232341980380479536249690072114183462561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082E0U * q11EdgeS002G001082E0U) = N3.frac (144698232341980380479536249690072114183462561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0U ^ 2) = (q11EdgeS002G001082E0U * q11EdgeS002G001082E0U) := pow_two q11EdgeS002G001082E0U
  have hBridge8 : (q11EdgeS002G001082E0U ^ 2) = N3.frac (144698232341980380479536249690072114183462561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144698232341980380479536249690072114183462561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (145211848175481790973358749690072114183462561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082E0U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (145211848175481790973358749690072114183462561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082E0LogArgument = N3.frac (145211848175481790973358749690072114183462561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145211848175481790973358749690072114183462561 : Int) * 25196267012908894844929516528876464025000000 = (145211848175481790973358749690072114183462561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082E0U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082E0AtanArgument_exact : q11EdgeS002G001082E0U / q11EdgeS002G001082Y = q11EdgeS002G001082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G001082E0U = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15248297050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12029057832680844688081 : Int) * 1003917666203935169 * (15248297050000000000 : Int) = (255937400695337121023 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082E0U / q11EdgeS002G001082Y) = N3.frac (255937400695337121023) (15248297050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082E0AtanArgument = N3.frac (255937400695337121023) (15248297050000000000) := rfl
  have hInt10 : (15248297050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15248297050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255937400695337121023 : Int) * 15248297050000000000 = (255937400695337121023 : Int) * 15248297050000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082E0U / q11EdgeS002G001082Y) = q11EdgeS002G001082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082E0LogK : Int := 3
def q11EdgeS002G001082E0LogDown : Rat := ((792092115659 : Rat) / 1099511627776)
def q11EdgeS002G001082E0LogUp : Rat := ((198023028915 : Rat) / 274877906944)
def q11EdgeS002G001082E0LogY : Rat := ((-307419512117 : Rat) / 1891603743435)
theorem q11EdgeS002G001082E0LogK_exact : logRed q11EdgeS002G001082E0LogArgument = q11EdgeS002G001082E0LogK := by
  have hBridge1 : q11EdgeS002G001082E0LogArgument = N3.frac (145211848175481790973358749690072114183462561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5372596361663668811175209478733589949435041 : Int) * 145211848175481790973358749690072114183462561 + (-30963501330508442046039527387902730737089885 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082E0LogArgument.num = (145211848175481790973358749690072114183462561 : Int) ∧ q11EdgeS002G001082E0LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (5372596361663668811175209478733589949435041) (-30963501330508442046039527387902730737089885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145211848175481790973358749690072114183462561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145211848175481790973358749690072114183462561 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145211848175481790973358749690072114183462561 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100785068051635579379718066115505856100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145211848175481790973358749690072114183462561 : Int) * 1 * (100785068051635579379718066115505856100000000 : Int) = (145211848175481790973358749690072114183462561 : Int) * 25196267012908894844929516528876464025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082E0LogArgument / pow2z (2 : Int)) = N3.frac (145211848175481790973358749690072114183462561) (100785068051635579379718066115505856100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100785068051635579379718066115505856100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100785068051635579379718066115505856099999999 rfl
  have hInt41 : (4 : Int) * 100785068051635579379718066115505856100000000 < (145211848175481790973358749690072114183462561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32495272319903055401203984608192918150387682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G001082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145211848175481790973358749690072114183462561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G001082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G001082E0LogDown_exact : rdn (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK) = q11EdgeS002G001082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogArgument = N3.frac (145211848175481790973358749690072114183462561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201570136103271158759436132231011712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145211848175481790973358749690072114183462561 : Int) * 1 * (201570136103271158759436132231011712200000000 : Int) = (145211848175481790973358749690072114183462561 : Int) * 25196267012908894844929516528876464025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK) = N3.frac (145211848175481790973358749690072114183462561) (201570136103271158759436132231011712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201570136103271158759436132231011712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792092115659 : Int) * 201570136103271158759436132231011712200000000 ≤ (145211848175481790973358749690072114183462561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 72729433847226512993178926178636205263694336 rfl
  have hInt18 : (145211848175481790973358749690072114183462561 : Int) * 1099511627776 < ((792092115659 : Int)+1) * 201570136103271158759436132231011712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 128840702256044645766257206052375506936305663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK)) = N3.frac (792092115659) 1099511627776 := root129_rdn_cert (792092115659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082E0LogDown = N3.frac (792092115659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792092115659 : Int) * 1099511627776 = (792092115659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK)) = q11EdgeS002G001082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082E0LogUp_exact : rup (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK) = q11EdgeS002G001082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G001082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G001082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogArgument = N3.frac (145211848175481790973358749690072114183462561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201570136103271158759436132231011712200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145211848175481790973358749690072114183462561 : Int) * 1 * (201570136103271158759436132231011712200000000 : Int) = (145211848175481790973358749690072114183462561 : Int) * 25196267012908894844929516528876464025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK) = N3.frac (145211848175481790973358749690072114183462561) (201570136103271158759436132231011712200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201570136103271158759436132231011712200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792092115660 : Int)-1) * 201570136103271158759436132231011712200000000 < (145211848175481790973358749690072114183462561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72729433847226512993178926178636205263694335 rfl
  have hInt18 : (145211848175481790973358749690072114183462561 : Int) * 1099511627776 ≤ (792092115660 : Int) * 201570136103271158759436132231011712200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128840702256044645766257206052375506936305664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK)) = N3.frac (792092115660) 1099511627776 := root129_rup_cert (792092115660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082E0LogUp = N3.frac (198023028915) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792092115660 : Int) * 274877906944 = (198023028915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082E0LogArgument / pow2z q11EdgeS002G001082E0LogK)) = q11EdgeS002G001082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082E0LogY_exact : logCoordinate q11EdgeS002G001082E0LogDown = q11EdgeS002G001082E0LogY := by
  have hBridge1 : q11EdgeS002G001082E0LogDown = N3.frac (792092115659) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792092115659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-307419512117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082E0LogDown - (1 : Rat)) = N3.frac (-307419512117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792092115659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1891603743435 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082E0LogDown + (1 : Rat)) = N3.frac (1891603743435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-307419512117 : Int) * 1099511627776 * (1891603743435 : Int) = (-307419512117 : Int) * 1099511627776 * (1891603743435 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082E0LogDown - (1 : Rat)) / (q11EdgeS002G001082E0LogDown + (1 : Rat))) = N3.frac (-307419512117) (1891603743435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082E0LogDown = ((q11EdgeS002G001082E0LogDown - (1 : Rat)) / (q11EdgeS002G001082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082E0LogDown = N3.frac (-307419512117) (1891603743435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt23 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-307419512117 : Int) * 1891603743435 = (-307419512117 : Int) * 1891603743435 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082E0LogDown = q11EdgeS002G001082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082E0LogH0 : Rat := ((6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724 : Rat) / 6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875)
def q11EdgeS002G001082E0LogH1 : Rat := ((610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441 : Rat) / 1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875)
def q11EdgeS002G001082E0LogH2 : Rat := ((102728127956266975375353302255572433474315971901076223903099036115485152544 : Rat) / 503934015251765066350955689948126502905401952284354810068643940802879671875)
def q11EdgeS002G001082E0LogH3 : Rat := ((20541652038885217735907835588918181976742567304321 : Rat) / 140835890569376117093754480127219880249499526606875)
def q11EdgeS002G001082E0LogH4 : Rat := ((4467819194646960794442964 : Rat) / 39359811943950358361591475)
def q11EdgeS002G001082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082E0LogP1 : Rat := ((94506756430254309821689 : Rat) / 3578164722177305305599225)
def q11EdgeS002G001082E0LogP2 : Rat := ((8931527010967414337652302781905947490974812721 : Rat) / 12803262779034192463068589102474534568136320600625)
def q11EdgeS002G001082E0LogP3 : Rat := ((844089647775734740516965567325794529857272989250410947589867678905769 : Rat) / 45812183204705915122814153631647863900491086571304982733513085527534515625)
def q11EdgeS002G001082E0LogP4 : Rat := ((79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841 : Rat) / 163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625)
def q11EdgeS002G001082E0LogP5 : Rat := ((7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449 : Rat) / 586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625)
def q11EdgeS002G001082E0LogP6 : Rat := ((712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361 : Rat) / 2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625)
theorem q11EdgeS002G001082E0LogH6_exact : hsum (q11EdgeS002G001082E0LogY ^ 2) 6 0 = q11EdgeS002G001082E0LogH6 := by
  have hBridge1 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt2 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge6 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge8 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082E0LogH5_exact : hsum (q11EdgeS002G001082E0LogY ^ 2) 5 1 = q11EdgeS002G001082E0LogH5 := by
  have hBridge1 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt2 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge6 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge8 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94506756430254309821689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3578164722177305305599225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH6)) = q11EdgeS002G001082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 5 0 q11EdgeS002G001082E0LogH6 q11EdgeS002G001082E0LogH5 q11EdgeS002G001082E0LogH6_exact hBridge32
theorem q11EdgeS002G001082E0LogH4_exact : hsum (q11EdgeS002G001082E0LogY ^ 2) 4 2 = q11EdgeS002G001082E0LogH4 := by
  have hBridge1 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt2 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge6 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge8 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogH4 = N3.frac (4467819194646960794442964) (39359811943950358361591475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39359811943950358361591475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94506756430254309821689 : Int) * (1 : Int) * (39359811943950358361591475 : Int) = (94506756430254309821689 : Int) * 3578164722177305305599225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH5) = N3.frac (94506756430254309821689) (39359811943950358361591475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39359811943950358361591475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39359811943950358361591475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39359811943950358361591475 + (94506756430254309821689 : Int) * 9) * (39359811943950358361591475 : Int) = (4467819194646960794442964 : Int) * 9 * 39359811943950358361591475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH5)) = N3.frac (4467819194646960794442964) (39359811943950358361591475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39359811943950358361591475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39359811943950358361591475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4467819194646960794442964 : Int) * 39359811943950358361591475 = (4467819194646960794442964 : Int) * 39359811943950358361591475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH5)) = q11EdgeS002G001082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 4 1 q11EdgeS002G001082E0LogH5 q11EdgeS002G001082E0LogH4 q11EdgeS002G001082E0LogH5_exact hBridge32
theorem q11EdgeS002G001082E0LogH3_exact : hsum (q11EdgeS002G001082E0LogY ^ 2) 3 3 = q11EdgeS002G001082E0LogH3 := by
  have hBridge1 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt2 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge6 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge8 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogH3 = N3.frac (20541652038885217735907835588918181976742567304321) (140835890569376117093754480127219880249499526606875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E0LogH4 = N3.frac (4467819194646960794442964) (39359811943950358361591475) := rfl
  have hInt19 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39359811943950358361591475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140835890569376117093754480127219880249499526606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94506756430254309821689 : Int) * (4467819194646960794442964 : Int) * (140835890569376117093754480127219880249499526606875 : Int) = (422239100402915293942909856458199083956920646196 : Int) * 3578164722177305305599225 * 39359811943950358361591475 := rfl
  have hBridge23 : ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH4) = N3.frac (422239100402915293942909856458199083956920646196) (140835890569376117093754480127219880249499526606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140835890569376117093754480127219880249499526606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140835890569376117093754480127219880249499526606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140835890569376117093754480127219880249499526606875 + (422239100402915293942909856458199083956920646196 : Int) * 7) * (140835890569376117093754480127219880249499526606875 : Int) = (20541652038885217735907835588918181976742567304321 : Int) * 7 * 140835890569376117093754480127219880249499526606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH4)) = N3.frac (20541652038885217735907835588918181976742567304321) (140835890569376117093754480127219880249499526606875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140835890569376117093754480127219880249499526606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140835890569376117093754480127219880249499526606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20541652038885217735907835588918181976742567304321 : Int) * 140835890569376117093754480127219880249499526606875 = (20541652038885217735907835588918181976742567304321 : Int) * 140835890569376117093754480127219880249499526606875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH4)) = q11EdgeS002G001082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 3 2 q11EdgeS002G001082E0LogH4 q11EdgeS002G001082E0LogH3 q11EdgeS002G001082E0LogH4_exact hBridge32
theorem q11EdgeS002G001082E0LogH2_exact : hsum (q11EdgeS002G001082E0LogY ^ 2) 2 4 = q11EdgeS002G001082E0LogH2 := by
  have hBridge1 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt2 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge6 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge8 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogH2 = N3.frac (102728127956266975375353302255572433474315971901076223903099036115485152544) (503934015251765066350955689948126502905401952284354810068643940802879671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E0LogH3 = N3.frac (20541652038885217735907835588918181976742567304321) (140835890569376117093754480127219880249499526606875) := rfl
  have hInt19 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140835890569376117093754480127219880249499526606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94506756430254309821689 : Int) * (20541652038885217735907835588918181976742567304321 : Int) * (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) = (1941324905913962105162164265947132893235581444205261889370247954909218169 : Int) * 3578164722177305305599225 * 140835890569376117093754480127219880249499526606875 := rfl
  have hBridge23 : ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH3) = N3.frac (1941324905913962105162164265947132893235581444205261889370247954909218169) (503934015251765066350955689948126502905401952284354810068643940802879671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 503934015251765066350955689948126502905401952284354810068643940802879671875 + (1941324905913962105162164265947132893235581444205261889370247954909218169 : Int) * 5) * (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) = (102728127956266975375353302255572433474315971901076223903099036115485152544 : Int) * 5 * 503934015251765066350955689948126502905401952284354810068643940802879671875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH3)) = N3.frac (102728127956266975375353302255572433474315971901076223903099036115485152544) (503934015251765066350955689948126502905401952284354810068643940802879671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102728127956266975375353302255572433474315971901076223903099036115485152544 : Int) * 503934015251765066350955689948126502905401952284354810068643940802879671875 = (102728127956266975375353302255572433474315971901076223903099036115485152544 : Int) * 503934015251765066350955689948126502905401952284354810068643940802879671875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH3)) = q11EdgeS002G001082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 2 3 q11EdgeS002G001082E0LogH3 q11EdgeS002G001082E0LogH2 q11EdgeS002G001082E0LogH3_exact hBridge32
theorem q11EdgeS002G001082E0LogH1_exact : hsum (q11EdgeS002G001082E0LogY ^ 2) 1 5 = q11EdgeS002G001082E0LogH1 := by
  have hBridge1 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt2 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge6 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge8 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogH1 = N3.frac (610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441) (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E0LogH2 = N3.frac (102728127956266975375353302255572433474315971901076223903099036115485152544) (503934015251765066350955689948126502905401952284354810068643940802879671875) := rfl
  have hInt19 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (503934015251765066350955689948126502905401952284354810068643940802879671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94506756430254309821689 : Int) * (102728127956266975375353302255572433474315971901076223903099036115485152544 : Int) * (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) = (9708502167298921505754325391961339032721550164377211856849731957181923218246239658275191604726816 : Int) * 3578164722177305305599225 * 503934015251765066350955689948126502905401952284354810068643940802879671875 := rfl
  have hBridge23 : ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH2) = N3.frac (9708502167298921505754325391961339032721550164377211856849731957181923218246239658275191604726816) (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 + (9708502167298921505754325391961339032721550164377211856849731957181923218246239658275191604726816 : Int) * 3) * (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) = (610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441 : Int) * 3 * 1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH2)) = N3.frac (610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441) (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441 : Int) * 1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 = (610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441 : Int) * 1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH2)) = q11EdgeS002G001082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 1 4 q11EdgeS002G001082E0LogH2 q11EdgeS002G001082E0LogH1 q11EdgeS002G001082E0LogH2_exact hBridge32
theorem q11EdgeS002G001082E0LogH0_exact : hsum (q11EdgeS002G001082E0LogY ^ 2) 0 6 = q11EdgeS002G001082E0LogH0 := by
  have hBridge1 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt2 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge6 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge8 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082E0LogH0 = N3.frac (6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724) (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082E0LogH1 = N3.frac (610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441) (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875) := rfl
  have hInt19 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94506756430254309821689 : Int) * (610761474060307549247433538033460212439797948824109704163347934805498887830879667750842647689492441 : Int) * (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) = (57721085866000571329180218793222980896342208454274981798977527494096758371098488611829170852740896749326557100509623352849 : Int) * 3578164722177305305599225 * 1803158915679025883225037637924496620221229195979197476919494608544950893837900284277702368254296875 := rfl
  have hBridge23 : ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH1) = N3.frac (57721085866000571329180218793222980896342208454274981798977527494096758371098488611829170852740896749326557100509623352849) (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 + (57721085866000571329180218793222980896342208454274981798977527494096758371098488611829170852740896749326557100509623352849 : Int) * 1) * (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) = (6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724 : Int) * 1 * 6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH1)) = N3.frac (6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724) (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724 : Int) * 6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 = (6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724 : Int) * 6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082E0LogY ^ 2) * q11EdgeS002G001082E0LogH1)) = q11EdgeS002G001082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 0 5 q11EdgeS002G001082E0LogH1 q11EdgeS002G001082E0LogH0 q11EdgeS002G001082E0LogH1_exact hBridge32
theorem q11EdgeS002G001082E0LogP0_exact : (q11EdgeS002G001082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082E0LogP0 := by
  have hBridge1 : q11EdgeS002G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082E0LogP1_exact : (q11EdgeS002G001082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082E0LogP1 := by
  have hBridge1 : q11EdgeS002G001082E0LogP1 = N3.frac (94506756430254309821689) (3578164722177305305599225) := rfl
  have hBridge2 : q11EdgeS002G001082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt4 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge8 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge10 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94506756430254309821689 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1 * 3578164722177305305599225 := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogP0 * (q11EdgeS002G001082E0LogY ^ 2)) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94506756430254309821689 : Int) * 3578164722177305305599225 = (94506756430254309821689 : Int) * 3578164722177305305599225 := rfl
  have hBridge19 : (q11EdgeS002G001082E0LogP0 * (q11EdgeS002G001082E0LogY ^ 2)) = q11EdgeS002G001082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 0 q11EdgeS002G001082E0LogP0 q11EdgeS002G001082E0LogP1 q11EdgeS002G001082E0LogP0_exact hBridge19
theorem q11EdgeS002G001082E0LogP2_exact : (q11EdgeS002G001082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082E0LogP2 := by
  have hBridge1 : q11EdgeS002G001082E0LogP2 = N3.frac (8931527010967414337652302781905947490974812721) (12803262779034192463068589102474534568136320600625) := rfl
  have hBridge2 : q11EdgeS002G001082E0LogP1 = N3.frac (94506756430254309821689) (3578164722177305305599225) := rfl
  have hBridge3 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt4 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge8 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge10 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge9.trans hBridge8
  have hInt11 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12803262779034192463068589102474534568136320600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94506756430254309821689 : Int) * (94506756430254309821689 : Int) * (12803262779034192463068589102474534568136320600625 : Int) = (8931527010967414337652302781905947490974812721 : Int) * 3578164722177305305599225 * 3578164722177305305599225 := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogP1 * (q11EdgeS002G001082E0LogY ^ 2)) = N3.frac (8931527010967414337652302781905947490974812721) (12803262779034192463068589102474534568136320600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12803262779034192463068589102474534568136320600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12803262779034192463068589102474534568136320600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8931527010967414337652302781905947490974812721 : Int) * 12803262779034192463068589102474534568136320600625 = (8931527010967414337652302781905947490974812721 : Int) * 12803262779034192463068589102474534568136320600625 := rfl
  have hBridge19 : (q11EdgeS002G001082E0LogP1 * (q11EdgeS002G001082E0LogY ^ 2)) = q11EdgeS002G001082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 1 q11EdgeS002G001082E0LogP1 q11EdgeS002G001082E0LogP2 q11EdgeS002G001082E0LogP1_exact hBridge19
theorem q11EdgeS002G001082E0LogP3_exact : (q11EdgeS002G001082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082E0LogP3 := by
  have hBridge1 : q11EdgeS002G001082E0LogP3 = N3.frac (844089647775734740516965567325794529857272989250410947589867678905769) (45812183204705915122814153631647863900491086571304982733513085527534515625) := rfl
  have hBridge2 : q11EdgeS002G001082E0LogP2 = N3.frac (8931527010967414337652302781905947490974812721) (12803262779034192463068589102474534568136320600625) := rfl
  have hBridge3 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt4 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge8 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge10 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge9.trans hBridge8
  have hInt11 : (12803262779034192463068589102474534568136320600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45812183204705915122814153631647863900491086571304982733513085527534515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8931527010967414337652302781905947490974812721 : Int) * (94506756430254309821689 : Int) * (45812183204705915122814153631647863900491086571304982733513085527534515625 : Int) = (844089647775734740516965567325794529857272989250410947589867678905769 : Int) * 12803262779034192463068589102474534568136320600625 * 3578164722177305305599225 := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogP2 * (q11EdgeS002G001082E0LogY ^ 2)) = N3.frac (844089647775734740516965567325794529857272989250410947589867678905769) (45812183204705915122814153631647863900491086571304982733513085527534515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45812183204705915122814153631647863900491086571304982733513085527534515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45812183204705915122814153631647863900491086571304982733513085527534515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (844089647775734740516965567325794529857272989250410947589867678905769 : Int) * 45812183204705915122814153631647863900491086571304982733513085527534515625 = (844089647775734740516965567325794529857272989250410947589867678905769 : Int) * 45812183204705915122814153631647863900491086571304982733513085527534515625 := rfl
  have hBridge19 : (q11EdgeS002G001082E0LogP2 * (q11EdgeS002G001082E0LogY ^ 2)) = q11EdgeS002G001082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 2 q11EdgeS002G001082E0LogP2 q11EdgeS002G001082E0LogP3 q11EdgeS002G001082E0LogP2_exact hBridge19
theorem q11EdgeS002G001082E0LogP4_exact : (q11EdgeS002G001082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082E0LogP4 := by
  have hBridge1 : q11EdgeS002G001082E0LogP4 = N3.frac (79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841) (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625) := rfl
  have hBridge2 : q11EdgeS002G001082E0LogP3 = N3.frac (844089647775734740516965567325794529857272989250410947589867678905769) (45812183204705915122814153631647863900491086571304982733513085527534515625) := rfl
  have hBridge3 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt4 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge8 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge10 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge9.trans hBridge8
  have hInt11 : (45812183204705915122814153631647863900491086571304982733513085527534515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (844089647775734740516965567325794529857272989250410947589867678905769 : Int) * (94506756430254309821689 : Int) * (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 : Int) = (79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841 : Int) * 45812183204705915122814153631647863900491086571304982733513085527534515625 * 3578164722177305305599225 := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogP3 * (q11EdgeS002G001082E0LogY ^ 2)) = N3.frac (79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841) (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841 : Int) * 163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 = (79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841 : Int) * 163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 := rfl
  have hBridge19 : (q11EdgeS002G001082E0LogP3 * (q11EdgeS002G001082E0LogY ^ 2)) = q11EdgeS002G001082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 3 q11EdgeS002G001082E0LogP3 q11EdgeS002G001082E0LogP4 q11EdgeS002G001082E0LogP3_exact hBridge19
theorem q11EdgeS002G001082E0LogP5_exact : (q11EdgeS002G001082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082E0LogP5 := by
  have hBridge1 : q11EdgeS002G001082E0LogP5 = N3.frac (7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449) (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625) := rfl
  have hBridge2 : q11EdgeS002G001082E0LogP4 = N3.frac (79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841) (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625) := rfl
  have hBridge3 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt4 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge8 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge10 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge9.trans hBridge8
  have hInt11 : (163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79772174747640514674141495071277462286553636590564850381797188288128512578570300421023423841 : Int) * (94506756430254309821689 : Int) * (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 : Int) = (7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449 : Int) * 163923537789002353020457967084045147292839017816290679719954055322268263076172753116154760750390625 * 3578164722177305305599225 := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogP4 * (q11EdgeS002G001082E0LogY ^ 2)) = N3.frac (7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449) (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449 : Int) * 586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 = (7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449 : Int) * 586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 := rfl
  have hBridge19 : (q11EdgeS002G001082E0LogP4 * (q11EdgeS002G001082E0LogY ^ 2)) = q11EdgeS002G001082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 4 q11EdgeS002G001082E0LogP4 q11EdgeS002G001082E0LogP5 q11EdgeS002G001082E0LogP4_exact hBridge19
theorem q11EdgeS002G001082E0LogP6_exact : (q11EdgeS002G001082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082E0LogP6 := by
  have hBridge1 : q11EdgeS002G001082E0LogP6 = N3.frac (712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361) (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625) := rfl
  have hBridge2 : q11EdgeS002G001082E0LogP5 = N3.frac (7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449) (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625) := rfl
  have hBridge3 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hInt4 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge8 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge10 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge9.trans hBridge8
  have hInt11 : (586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7539009488786945685044747301917517728814567841174785828695580432205395805326050140710960174968663676173896981487449 : Int) * (94506756430254309821689 : Int) * (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 : Int) = (712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361 : Int) * 586545420051106612115378011883592461180730887575844486827709753602347190879467660454867781375167120362609125145418447265625 * 3578164722177305305599225 := rfl
  have hBridge15 : (q11EdgeS002G001082E0LogP5 * (q11EdgeS002G001082E0LogY ^ 2)) = N3.frac (712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361) (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361 : Int) * 2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 = (712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361 : Int) * 2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 := rfl
  have hBridge19 : (q11EdgeS002G001082E0LogP5 * (q11EdgeS002G001082E0LogY ^ 2)) = q11EdgeS002G001082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0LogY ^ 2) 5 q11EdgeS002G001082E0LogP5 q11EdgeS002G001082E0LogP6 q11EdgeS002G001082E0LogP5_exact hBridge19
def q11EdgeS002G001082E0LogPositive : QI := ⟨((240724031351 : Rat) / 137438953472), ((1925792251059 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082E0LogPositive_exact : logPos q11EdgeS002G001082E0LogArgument q11EdgeS002G001082E0LogK = q11EdgeS002G001082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082E0LogArgument q11EdgeS002G001082E0LogK q11EdgeS002G001082E0LogDown q11EdgeS002G001082E0LogUp q11EdgeS002G001082E0LogY q11EdgeS002G001082E0LogH0 q11EdgeS002G001082E0LogP6 q11EdgeS002G001082E0LogPositive
    q11EdgeS002G001082E0LogDown_exact q11EdgeS002G001082E0LogUp_exact q11EdgeS002G001082E0LogY_exact q11EdgeS002G001082E0LogH0_exact q11EdgeS002G001082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E0LogDown = N3.frac (792092115659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082E0LogUp = N3.frac (198023028915) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G001082E0LogY = N3.frac (-307419512117) (1891603743435) := rfl
  have hBridge7 : q11EdgeS002G001082E0LogH0 = N3.frac (6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724) (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875) := rfl
  have hBridge8 : q11EdgeS002G001082E0LogP6 = N3.frac (712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361) (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792092115659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792092115658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1891603743435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1891603743434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-307419512117 : Int) * 1 < (0 : Int) * 1891603743435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307419512116 rfl
  have hBridge16 : q11EdgeS002G001082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082E0LogY) = N3.frac (307419512117) (1891603743435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-307419512117) (1891603743435))
  have hInt18 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-307419512117 : Int) * (6509720706428173304598338349512740053884381971788564336903784817119915858045242753615374765979579220738026933700112543274724 : Int) * (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 : Int) = (-2001215163588081623003144808056097572040980996493310906330827146849756602164359956629268148427555293624235288627294103641507701577830708 : Int) * 1891603743435 * 6451999620562172733269158130719517072988039763334289355104807289625819099674144265003545595126838323988700376599602919921875 := rfl
  have hBridge22 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0) = N3.frac (-2001215163588081623003144808056097572040980996493310906330827146849756602164359956629268148427555293624235288627294103641507701577830708) (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2001215163588081623003144808056097572040980996493310906330827146849756602164359956629268148427555293624235288627294103641507701577830708 : Int) * (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 : Int) = (-4002430327176163246006289616112195144081961992986621812661654293699513204328719913258536296855110587248470577254588207283015403155661416 : Int) * 1 * 12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) = N3.frac (-4002430327176163246006289616112195144081961992986621812661654293699513204328719913258536296855110587248470577254588207283015403155661416) (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3970014952030232101913115284842021259821467243053595111322089016141542616370058382851998449181455637993374614031112660849955696773867174284423044297908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (307419512117 : Int) * (712487333482163936178968514115293177587621863383016738374983677980287806264869229142414076654984558568539137453996956724165398489181481361 : Int) * (3970014952030232101913115284842021259821467243053595111322089016141542616370058382851998449181455637993374614031112660849955696773867174284423044297908935546875 : Int) = (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237 : Int) * 1891603743435 * 2098756129981538731482170648595125468454197103095930684820684015872422107733984731276626095720367416483281291467018047162852778441571425703369140625 := rfl
  have hBridge32 : ((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) = N3.frac (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237) (3970014952030232101913115284842021259821467243053595111322089016141542616370058382851998449181455637993374614031112660849955696773867174284423044297908935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1891603743435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-307419512117 : Int) * (-307419512117 : Int) * (3578164722177305305599225 : Int) = (94506756430254309821689 : Int) * 1891603743435 * 1891603743435 := rfl
  have hBridge37 : (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) = N3.frac (94506756430254309821689) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082E0LogY ^ 2) = (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogY) := pow_two q11EdgeS002G001082E0LogY
  have hBridge39 : (q11EdgeS002G001082E0LogY ^ 2) = N3.frac (94506756430254309821689) (3578164722177305305599225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3578164722177305305599225 - (94506756430254309821689 : Int) * 1) * (3578164722177305305599225 : Int) = (3483657965747050995777536 : Int) * 1 * 3578164722177305305599225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2)) = N3.frac (3483657965747050995777536) (3578164722177305305599225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3970014952030232101913115284842021259821467243053595111322089016141542616370058382851998449181455637993374614031112660849955696773867174284423044297908935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3578164722177305305599225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3865158617784198666044112338703780592980768006821415736821207918504338255843164169831353937842432201861933839890942224490577839877442377958630726041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3483657965747050995777536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237 : Int) * 3578164722177305305599225 * (3865158617784198666044112338703780592980768006821415736821207918504338255843164169831353937842432201861933839890942224490577839877442377958630726041600000000000 : Int) = (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237 : Int) * 3970014952030232101913115284842021259821467243053595111322089016141542616370058382851998449181455637993374614031112660849955696773867174284423044297908935546875 * (3483657965747050995777536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))) = N3.frac (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237) (3865158617784198666044112338703780592980768006821415736821207918504338255843164169831353937842432201861933839890942224490577839877442377958630726041600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3865158617784198666044112338703780592980768006821415736821207918504338255843164169831353937842432201861933839890942224490577839877442377958630726041600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237 : Int) * (1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 : Int) = (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237 : Int) * 1 * 3865158617784198666044112338703780592980768006821415736821207918504338255843164169831353937842432201861933839890942224490577839877442377958630726041600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2)))) = N3.frac (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237) (1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G001082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G001082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G001082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198023028915 : Int) * 1099511627776 - (792092115659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G001082E0LogUp - q11EdgeS002G001082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792092115659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792092115659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792092115659 : Int) = (1 : Int) * 1099511627776 * (792092115659 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082E0LogUp - q11EdgeS002G001082E0LogDown) / q11EdgeS002G001082E0LogDown) = N3.frac (1) (792092115659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4251674479562618532648523572574158652278844807503557310503328710354772081427480586814489331626675422048127223880036446939635623865186615754493798645760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4002430327176163246006289616112195144081961992986621812661654293699513204328719913258536296855110587248470577254588207283015403155661416 : Int) * 1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 - (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237 : Int) * 12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625) * (4251674479562618532648523572574158652278844807503557310503328710354772081427480586814489331626675422048127223880036446939635623865186615754493798645760000000000 : Int) = (-1394309829643353179740706777294283281466079217060204679779202859926660340808219610088674921089281915015968160496042966154324933703357759220360342307268815607819 : Int) * 12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 * 1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) = N3.frac (-1394309829643353179740706777294283281466079217060204679779202859926660340808219610088674921089281915015968160496042966154324933703357759220360342307268815607819) (4251674479562618532648523572574158652278844807503557310503328710354772081427480586814489331626675422048127223880036446939635623865186615754493798645760000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4251674479562618532648523572574158652278844807503557310503328710354772081427480586814489331626675422048127223880036446939635623865186615754493798645760000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (207601292947393483039478690067097590443302969116384634301920347185291605538451200528051236895833760842193712103517404635724395696542315222387392512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1394309829643353179740706777294283281466079217060204679779202859926660340808219610088674921089281915015968160496042966154324933703357759220360342307268815607819 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 4251674479562618532648523572574158652278844807503557310503328710354772081427480586814489331626675422048127223880036446939635623865186615754493798645760000000000) * (207601292947393483039478690067097590443302969116384634301920347185291605538451200528051236895833760842193712103517404635724395696542315222387392512000000000000000000000 : Int) = (363613218010700799522443261252806401156871723831160766267324549479180521422291664775840902230169072618045524777064833254327342467689519814982214425215411339614469547137 : Int) * 4251674479562618532648523572574158652278844807503557310503328710354772081427480586814489331626675422048127223880036446939635623865186615754493798645760000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) + ((q11EdgeS002G001082E0LogK : Rat) * L2.lo)) = N3.frac (363613218010700799522443261252806401156871723831160766267324549479180521422291664775840902230169072618045524777064833254327342467689519814982214425215411339614469547137) (207601292947393483039478690067097590443302969116384634301920347185291605538451200528051236895833760842193712103517404635724395696542315222387392512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4002430327176163246006289616112195144081961992986621812661654293699513204328719913258536296855110587248470577254588207283015403155661416 : Int) * 1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 + (219032508448629115981550825805627856542405352259489432814882113682538313345190314499766813756868392331308913541527745967745689347557059902669949151237 : Int) * 12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625) * (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 : Int) = (-2323849714466016904277897778292432746535527747122701883062415592568631734341751718949729228817179890809578723730472910952671419075461210151848797892535065570627 : Int) * 12204626634896605541409025285500005565279570137305773201411725495820475649371732680360943511289632267293046993016403159458775287744140625 * 1932579308892099333022056169351890296490384003410707868410603959252169127921582084915676968921216100930966919945471112245288919938721188979315363020800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) = N3.frac (-2323849714466016904277897778292432746535527747122701883062415592568631734341751718949729228817179890809578723730472910952671419075461210151848797892535065570627) (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792092115659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2323849714466016904277897778292432746535527747122701883062415592568631734341751718949729228817179890809578723730472910952671419075461210151848797892535065570627 : Int) * 792092115659 + (1 : Int) * 7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000) * (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 : Int) = (-2323849714457070818346075450289571667092675977623276816935624505558147411007696751039121705863109759804703224659003689869672534047377751946652155998135065570627 : Int) * 7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 * 792092115659 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) + ((q11EdgeS002G001082E0LogUp - q11EdgeS002G001082E0LogDown) / q11EdgeS002G001082E0LogDown)) = N3.frac (-2323849714457070818346075450289571667092675977623276816935624505558147411007696751039121705863109759804703224659003689869672534047377751946652155998135065570627) (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (69200430982464494346492896689032530147767656372128211433973449061763868512817066842683745631944586947397904034505801545241465232180771740795797504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2323849714457070818346075450289571667092675977623276816935624505558147411007696751039121705863109759804703224659003689869672534047377751946652155998135065570627 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000) * (69200430982464494346492896689032530147767656372128211433973449061763868512817066842683745631944586947397904034505801545241465232180771740795797504000000000000000000000 : Int) = (121204406019340219123786694678006237508156772546649309224112491281704095782285886071052862817212908660663444679847144588985836078855022513086323356256428391080901981141 : Int) * 7086124132604364221080872620956931087131408012505928850838881183924620135712467644690815552711125703413545373133394078232726039775311026257489664409600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) + ((q11EdgeS002G001082E0LogUp - q11EdgeS002G001082E0LogDown) / q11EdgeS002G001082E0LogDown)) + ((q11EdgeS002G001082E0LogK : Rat) * L2.hi)) = N3.frac (121204406019340219123786694678006237508156772546649309224112491281704095782285886071052862817212908660663444679847144588985836078855022513086323356256428391080901981141) (69200430982464494346492896689032530147767656372128211433973449061763868512817066842683745631944586947397904034505801545241465232180771740795797504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (207601292947393483039478690067097590443302969116384634301920347185291605538451200528051236895833760842193712103517404635724395696542315222387392512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1925792250808 : Int) * 207601292947393483039478690067097590443302969116384634301920347185291605538451200528051236895833760842193712103517404635724395696542315222387392512000000000000000000000 ≤ (363613218010700799522443261252806401156871723831160766267324549479180521422291664775840902230169072618045524777064833254327342467689519814982214425215411339614469547137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3324629997793957407893940582703193115029306372337715644099669854330774736202926717552319875782331125159355717294398593662442410043238151019991764914164055384430477312 rfl
  have hInt115 : (363613218010700799522443261252806401156871723831160766267324549479180521422291664775840902230169072618045524777064833254327342467689519814982214425215411339614469547137 : Int) * 1099511627776 < ((1925792250808 : Int)+1) * 207601292947393483039478690067097590443302969116384634301920347185291605538451200528051236895833760842193712103517404635724395696542315222387392512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204276662949599525631584749484394397328273662744046918657820677330960830802248273810498917020051429717034356386223006042061953286499077071367400747085835944615569522687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) + ((q11EdgeS002G001082E0LogK : Rat) * L2.lo))) = N3.frac (1925792250808) 1099511627776 := root129_rdn_cert (1925792250808 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (69200430982464494346492896689032530147767656372128211433973449061763868512817066842683745631944586947397904034505801545241465232180771740795797504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1925792251059 : Int)-1) * 69200430982464494346492896689032530147767656372128211433973449061763868512817066842683745631944586947397904034505801545241465232180771740795797504000000000000000000000 < (121204406019340219123786694678006237508156772546649309224112491281704095782285886071052862817212908660663444679847144588985836078855022513086323356256428391080901981141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43911774246962964046363135415994721719164852010794272022540501399064820241035131768949501698257833796073465530270950426543864585857487506095374709343257390644163772415 rfl
  have hInt119 : (121204406019340219123786694678006237508156772546649309224112491281704095782285886071052862817212908660663444679847144588985836078855022513086323356256428391080901981141 : Int) * 1099511627776 ≤ (1925792251059 : Int) * 69200430982464494346492896689032530147767656372128211433973449061763868512817066842683745631944586947397904034505801545241465232180771740795797504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25288656735501530300129761273037808428602804361333939411432947662699048271781935073734243933686753151324438504234851118697600646323284234700422794656742609355836227584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) + ((q11EdgeS002G001082E0LogUp - q11EdgeS002G001082E0LogDown) / q11EdgeS002G001082E0LogDown)) + ((q11EdgeS002G001082E0LogK : Rat) * L2.hi))) = N3.frac (1925792251059) 1099511627776 := root129_rup_cert (1925792251059 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082E0LogPositive.lo = N3.frac (240724031351) (137438953472) := rfl
  have hBridge122 : q11EdgeS002G001082E0LogPositive.hi = N3.frac (1925792251059) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1925792250808 : Int) * 137438953472 = (240724031351 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) + ((q11EdgeS002G001082E0LogK : Rat) * L2.lo))) = q11EdgeS002G001082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1925792251059 : Int) * 1099511627776 = (1925792251059 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082E0LogY * q11EdgeS002G001082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082E0LogY) * q11EdgeS002G001082E0LogP6) / ((1 : Rat) - (q11EdgeS002G001082E0LogY ^ 2))))) + ((q11EdgeS002G001082E0LogUp - q11EdgeS002G001082E0LogDown) / q11EdgeS002G001082E0LogDown)) + ((q11EdgeS002G001082E0LogK : Rat) * L2.hi))) = q11EdgeS002G001082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082E0LogValue : QI := ⟨((240724031351 : Rat) / 137438953472), ((1925792251059 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082E0LogValue_exact : logI q11EdgeS002G001082E0LogArgument = q11EdgeS002G001082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082E0LogArgument q11EdgeS002G001082E0LogK q11EdgeS002G001082E0LogPositive q11EdgeS002G001082E0LogValue q11EdgeS002G001082E0LogK_exact q11EdgeS002G001082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E0LogArgument = N3.frac (145211848175481790973358749690072114183462561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (145211848175481790973358749690072114183462561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145211848175481790973358749690072114183462560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082E0LogPositive.lo = N3.frac (240724031351) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G001082E0LogPositive.hi = N3.frac (1925792251059) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082E0LogValue.lo = N3.frac (240724031351) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G001082E0LogValue.hi = N3.frac (1925792251059) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (240724031351 : Int) * 137438953472 = (240724031351 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G001082E0LogPositive.lo = q11EdgeS002G001082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1925792251059 : Int) * 1099511627776 = (1925792251059 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082E0LogPositive.hi = q11EdgeS002G001082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082E0AtanMagnitude : Rat := ((255937400695337121023 : Rat) / 15248297050000000000)
def q11EdgeS002G001082E0AtanReduced : Rat := ((15248297050000000000 : Rat) / 255937400695337121023)
def q11EdgeS002G001082E0AtanRatio : Rat := ((15248297050000000000 : Rat) / 255937400695337121023)
def q11EdgeS002G001082E0AtanDown : Rat := ((65506955469 : Rat) / 1099511627776)
def q11EdgeS002G001082E0AtanUp : Rat := ((32753477735 : Rat) / 549755813888)
def q11EdgeS002G001082E0AtanIndex : Nat := 0
theorem q11EdgeS002G001082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082E0AtanArgument = q11EdgeS002G001082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082E0AtanArgument = N3.frac (255937400695337121023) (15248297050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15248297050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15248297049999999999 rfl
  have hInt5 : (0 : Int) * 15248297050000000000 ≤ (255937400695337121023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255937400695337121023 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082E0AtanMagnitude = N3.frac (255937400695337121023) (15248297050000000000) := rfl
  have hInt8 : (15248297050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15248297050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255937400695337121023 : Int) * 15248297050000000000 = (255937400695337121023 : Int) * 15248297050000000000 := rfl
  have hBridge11 : q11EdgeS002G001082E0AtanArgument = q11EdgeS002G001082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082E0AtanMagnitude = q11EdgeS002G001082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G001082E0AtanMagnitude = N3.frac (255937400695337121023) (15248297050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (15248297050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15248297049999999999 rfl
  have hInt5 : (1 : Int) * 15248297050000000000 < (255937400695337121023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240689103645337121022 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (15248297050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 15248297050000000000 * (255937400695337121023 : Int) = (15248297050000000000 : Int) * 1 * (255937400695337121023 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082E0AtanMagnitude) = N3.frac (15248297050000000000) (255937400695337121023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082E0AtanReduced = N3.frac (15248297050000000000) (255937400695337121023) := rfl
  have hInt14 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (15248297050000000000 : Int) * 255937400695337121023 = (15248297050000000000 : Int) * 255937400695337121023 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082E0AtanMagnitude) = q11EdgeS002G001082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082E0AtanIndex_exact : atIdx q11EdgeS002G001082E0AtanReduced = q11EdgeS002G001082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G001082E0AtanReduced = N3.frac (15248297050000000000) (255937400695337121023) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (255937400695337121023 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255937400695337121022 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (15248297050000000000 : Int) * 8 < (1 : Int) * 255937400695337121023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133951024295337121022 rfl
  have hBridge13 : q11EdgeS002G001082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082E0AtanIndex]
theorem q11EdgeS002G001082E0AtanRatio_exact : (q11EdgeS002G001082E0AtanReduced - (q11EdgeS002G001082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082E0AtanReduced * ((q11EdgeS002G001082E0AtanIndex : Rat) / 4)) = q11EdgeS002G001082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G001082E0AtanReduced = N3.frac (15248297050000000000) (255937400695337121023) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((15248297050000000000 : Int) * 1 - (0 : Int) * 255937400695337121023) * (255937400695337121023 : Int) = (15248297050000000000 : Int) * 255937400695337121023 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082E0AtanReduced - ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (15248297050000000000) (255937400695337121023) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15248297050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 255937400695337121023 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082E0AtanReduced * ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082E0AtanReduced * ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (15248297050000000000 : Int) * 1 * (255937400695337121023 : Int) = (15248297050000000000 : Int) * 255937400695337121023 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082E0AtanReduced - ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082E0AtanReduced * ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (15248297050000000000) (255937400695337121023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082E0AtanRatio = N3.frac (15248297050000000000) (255937400695337121023) := rfl
  have hInt35 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (255937400695337121023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (15248297050000000000 : Int) * 255937400695337121023 = (15248297050000000000 : Int) * 255937400695337121023 := rfl
  have hBridge38 : ((q11EdgeS002G001082E0AtanReduced - ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082E0AtanReduced * ((q11EdgeS002G001082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082E0AtanDown_exact : rdn q11EdgeS002G001082E0AtanRatio = q11EdgeS002G001082E0AtanDown := by
  have hBridge1 : q11EdgeS002G001082E0AtanRatio = N3.frac (15248297050000000000) (255937400695337121023) := rfl
  have hInt2 : 0 < (255937400695337121023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (65506955469 : Int) * 255937400695337121023 ≤ (15248297050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56420438003675275213 rfl
  have hInt4 : (15248297050000000000 : Int) * 1099511627776 < ((65506955469 : Int)+1) * 255937400695337121023 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199516962691661845809 rfl
  have hBridge5 : (rdn q11EdgeS002G001082E0AtanRatio) = N3.frac (65506955469) 1099511627776 := root129_rdn_cert (65506955469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65506955469 : Int) * 1099511627776 = (65506955469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082E0AtanRatio) = q11EdgeS002G001082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082E0AtanUp_exact : rup q11EdgeS002G001082E0AtanRatio = q11EdgeS002G001082E0AtanUp := by
  have hBridge1 : q11EdgeS002G001082E0AtanRatio = N3.frac (15248297050000000000) (255937400695337121023) := rfl
  have hInt2 : 0 < (255937400695337121023 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((65506955470 : Int)-1) * 255937400695337121023 < (15248297050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56420438003675275212 rfl
  have hInt4 : (15248297050000000000 : Int) * 1099511627776 ≤ (65506955470 : Int) * 255937400695337121023 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199516962691661845810 rfl
  have hBridge5 : (rup q11EdgeS002G001082E0AtanRatio) = N3.frac (65506955470) 1099511627776 := root129_rup_cert (65506955470 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082E0AtanUp = N3.frac (32753477735) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (65506955470 : Int) * 549755813888 = (32753477735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082E0AtanRatio) = q11EdgeS002G001082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082E0AtanH0 : Rat := ((992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G001082E0AtanH1 : Rat := ((820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G001082E0AtanH2 : Rat := ((135703238855829231622186861281066682858048174455079507870874340632177773877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G001082E0AtanH3 : Rat := ((16032263291277313023409379789901303407330402870775 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G001082E0AtanH4 : Rat := ((13259563564827562980678287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G001082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082E0AtanP1 : Rat := ((4291161214817549009961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G001082E0AtanP2 : Rat := ((18414064571554423000845872088996211277221521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G001082E0AtanP3 : Rat := ((79017719696600267931211539667477847417674888013258931804432570681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G001082E0AtanP4 : Rat := ((339077774045375775915754337395032727949341530810509771046063466522475030165633705553441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G001082E0AtanP5 : Rat := ((1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G001082E0AtanP6 : Rat := ((6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G001082E0AtanH6_exact : hsum (-q11EdgeS002G001082E0AtanDown ^ 2) 6 0 = q11EdgeS002G001082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge8 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (-4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082E0AtanH5_exact : hsum (-q11EdgeS002G001082E0AtanDown ^ 2) 5 1 = q11EdgeS002G001082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge8 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (-4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4291161214817549009961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH6)) = q11EdgeS002G001082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E0AtanDown ^ 2) 5 0 q11EdgeS002G001082E0AtanH6 q11EdgeS002G001082E0AtanH5 q11EdgeS002G001082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d5d543ca50cba093 : q11EdgeS002G001082E0AtanH4 = N3.frac (13259563564827562980678287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanH4_exact : hsum (-q11EdgeS002G001082E0AtanDown ^ 2) 4 2 = q11EdgeS002G001082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge8 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (-4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E0AtanH4 = N3.frac (13259563564827562980678287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5d543ca50cba093
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4291161214817549009961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4291161214817549009961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH5) = N3.frac (-4291161214817549009961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4291161214817549009961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13259563564827562980678287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH5)) = N3.frac (13259563564827562980678287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13259563564827562980678287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13259563564827562980678287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH5)) = q11EdgeS002G001082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E0AtanDown ^ 2) 4 1 q11EdgeS002G001082E0AtanH5 q11EdgeS002G001082E0AtanH4 q11EdgeS002G001082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e64a7d20f85e174 : q11EdgeS002G001082E0AtanH3 = N3.frac (16032263291277313023409379789901303407330402870775) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanH3_exact : hsum (-q11EdgeS002G001082E0AtanDown ^ 2) 3 3 = q11EdgeS002G001082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge8 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (-4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E0AtanH3 = N3.frac (16032263291277313023409379789901303407330402870775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e64a7d20f85e174
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E0AtanH4 = N3.frac (13259563564827562980678287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d5d543ca50cba093
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4291161214817549009961 : Int) * (13259563564827562980678287 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-6322102766088439547307624282544258412122157423 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH4) = N3.frac (-6322102766088439547307624282544258412122157423) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-6322102766088439547307624282544258412122157423 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16032263291277313023409379789901303407330402870775 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH4)) = N3.frac (16032263291277313023409379789901303407330402870775) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16032263291277313023409379789901303407330402870775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16032263291277313023409379789901303407330402870775 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH4)) = q11EdgeS002G001082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E0AtanDown ^ 2) 3 2 q11EdgeS002G001082E0AtanH4 q11EdgeS002G001082E0AtanH3 q11EdgeS002G001082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7c33e428adfdb74 : q11EdgeS002G001082E0AtanH2 = N3.frac (135703238855829231622186861281066682858048174455079507870874340632177773877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanH2_exact : hsum (-q11EdgeS002G001082E0AtanDown ^ 2) 2 4 = q11EdgeS002G001082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge8 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (-4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E0AtanH2 = N3.frac (135703238855829231622186861281066682858048174455079507870874340632177773877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7c33e428adfdb74
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E0AtanH3 = N3.frac (16032263291277313023409379789901303407330402870775) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6e64a7d20f85e174
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4291161214817549009961 : Int) * (16032263291277313023409379789901303407330402870775 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-68797026421272351145409255227608572133617120868630380897867373470789775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH3) = N3.frac (-68797026421272351145409255227608572133617120868630380897867373470789775) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-68797026421272351145409255227608572133617120868630380897867373470789775 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135703238855829231622186861281066682858048174455079507870874340632177773877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH3)) = N3.frac (135703238855829231622186861281066682858048174455079507870874340632177773877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135703238855829231622186861281066682858048174455079507870874340632177773877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135703238855829231622186861281066682858048174455079507870874340632177773877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH3)) = q11EdgeS002G001082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E0AtanDown ^ 2) 2 3 q11EdgeS002G001082E0AtanH3 q11EdgeS002G001082E0AtanH2 q11EdgeS002G001082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_adce100331a74ed5 : q11EdgeS002G001082E0AtanH1 = N3.frac (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanH1_exact : hsum (-q11EdgeS002G001082E0AtanDown ^ 2) 1 5 = q11EdgeS002G001082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge8 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (-4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E0AtanH1 = N3.frac (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_adce100331a74ed5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E0AtanH2 = N3.frac (135703238855829231622186861281066682858048174455079507870874340632177773877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7c33e428adfdb74
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4291161214817549009961 : Int) * (135703238855829231622186861281066682858048174455079507870874340632177773877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-582324475303256185119634855716113924470173104689762424388297353115997927825120420570490278588797 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH2) = N3.frac (-582324475303256185119634855716113924470173104689762424388297353115997927825120420570490278588797) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-582324475303256185119634855716113924470173104689762424388297353115997927825120420570490278588797 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH2)) = N3.frac (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH2)) = q11EdgeS002G001082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E0AtanDown ^ 2) 1 4 q11EdgeS002G001082E0AtanH2 q11EdgeS002G001082E0AtanH1 q11EdgeS002G001082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0550c028a0464583 : q11EdgeS002G001082E0AtanH0 = N3.frac (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanH0_exact : hsum (-q11EdgeS002G001082E0AtanDown ^ 2) 0 6 = q11EdgeS002G001082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge8 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (-4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082E0AtanH0 = N3.frac (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0550c028a0464583
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082E0AtanH1 = N3.frac (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_adce100331a74ed5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4291161214817549009961 : Int) * (820608035403640613166724452308129222348630721793242029156446126952206600642071250497128932634815369 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1173787124697242906842171101826514484285409048803720201538950868511712074487017690492337517282695841817486644695325630203 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH1) = N3.frac (-1173787124697242906842171101826514484285409048803720201538950868511712074487017690492337517282695841817486644695325630203) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1173787124697242906842171101826514484285409048803720201538950868511712074487017690492337517282695841817486644695325630203 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH1)) = N3.frac (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082E0AtanDown ^ 2)) * q11EdgeS002G001082E0AtanH1)) = q11EdgeS002G001082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082E0AtanDown ^ 2) 0 5 q11EdgeS002G001082E0AtanH1 q11EdgeS002G001082E0AtanH0 q11EdgeS002G001082E0AtanH1_exact hBridge33
theorem q11EdgeS002G001082E0AtanP0_exact : (q11EdgeS002G001082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_97ad86706b9eed39 : q11EdgeS002G001082E0AtanP1 = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanP1_exact : (q11EdgeS002G001082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G001082E0AtanP1 = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97ad86706b9eed39
  have hBridge2 : q11EdgeS002G001082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge10 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4291161214817549009961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0AtanP0 * (q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4291161214817549009961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4291161214817549009961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E0AtanP0 * (q11EdgeS002G001082E0AtanDown ^ 2)) = q11EdgeS002G001082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0AtanDown ^ 2) 0 q11EdgeS002G001082E0AtanP0 q11EdgeS002G001082E0AtanP1 q11EdgeS002G001082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6c6ce1bb796d4e94 : q11EdgeS002G001082E0AtanP2 = N3.frac (18414064571554423000845872088996211277221521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanP2_exact : (q11EdgeS002G001082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G001082E0AtanP2 = N3.frac (18414064571554423000845872088996211277221521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c6ce1bb796d4e94
  have hBridge2 : q11EdgeS002G001082E0AtanP1 = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97ad86706b9eed39
  have hBridge3 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge10 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4291161214817549009961 : Int) * (4291161214817549009961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (18414064571554423000845872088996211277221521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0AtanP1 * (q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (18414064571554423000845872088996211277221521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18414064571554423000845872088996211277221521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (18414064571554423000845872088996211277221521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E0AtanP1 * (q11EdgeS002G001082E0AtanDown ^ 2)) = q11EdgeS002G001082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0AtanDown ^ 2) 1 q11EdgeS002G001082E0AtanP1 q11EdgeS002G001082E0AtanP2 q11EdgeS002G001082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98f940910affe004 : q11EdgeS002G001082E0AtanP3 = N3.frac (79017719696600267931211539667477847417674888013258931804432570681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanP3_exact : (q11EdgeS002G001082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G001082E0AtanP3 = N3.frac (79017719696600267931211539667477847417674888013258931804432570681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98f940910affe004
  have hBridge2 : q11EdgeS002G001082E0AtanP2 = N3.frac (18414064571554423000845872088996211277221521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c6ce1bb796d4e94
  have hBridge3 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge10 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18414064571554423000845872088996211277221521 : Int) * (4291161214817549009961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (79017719696600267931211539667477847417674888013258931804432570681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0AtanP2 * (q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (79017719696600267931211539667477847417674888013258931804432570681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79017719696600267931211539667477847417674888013258931804432570681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (79017719696600267931211539667477847417674888013258931804432570681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E0AtanP2 * (q11EdgeS002G001082E0AtanDown ^ 2)) = q11EdgeS002G001082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0AtanDown ^ 2) 2 q11EdgeS002G001082E0AtanP2 q11EdgeS002G001082E0AtanP3 q11EdgeS002G001082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e051c96d4523c436 : q11EdgeS002G001082E0AtanP4 = N3.frac (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanP4_exact : (q11EdgeS002G001082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G001082E0AtanP4 = N3.frac (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e051c96d4523c436
  have hBridge2 : q11EdgeS002G001082E0AtanP3 = N3.frac (79017719696600267931211539667477847417674888013258931804432570681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_98f940910affe004
  have hBridge3 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge10 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79017719696600267931211539667477847417674888013258931804432570681 : Int) * (4291161214817549009961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0AtanP3 * (q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E0AtanP3 * (q11EdgeS002G001082E0AtanDown ^ 2)) = q11EdgeS002G001082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0AtanDown ^ 2) 3 q11EdgeS002G001082E0AtanP3 q11EdgeS002G001082E0AtanP4 q11EdgeS002G001082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_009dee159ac78cf7 : q11EdgeS002G001082E0AtanP5 = N3.frac (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanP5_exact : (q11EdgeS002G001082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G001082E0AtanP5 = N3.frac (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_009dee159ac78cf7
  have hBridge2 : q11EdgeS002G001082E0AtanP4 = N3.frac (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e051c96d4523c436
  have hBridge3 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge10 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339077774045375775915754337395032727949341530810509771046063466522475030165633705553441 : Int) * (4291161214817549009961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0AtanP4 * (q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E0AtanP4 * (q11EdgeS002G001082E0AtanDown ^ 2)) = q11EdgeS002G001082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0AtanDown ^ 2) 4 q11EdgeS002G001082E0AtanP4 q11EdgeS002G001082E0AtanP5 q11EdgeS002G001082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2d5436c8b79a6e50 : q11EdgeS002G001082E0AtanP6 = N3.frac (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanP6_exact : (q11EdgeS002G001082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G001082E0AtanP6 = N3.frac (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d5436c8b79a6e50
  have hBridge2 : q11EdgeS002G001082E0AtanP5 = N3.frac (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_009dee159ac78cf7
  have hBridge3 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (65506955469 : Int) * (65506955469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4291161214817549009961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082E0AtanDown ^ 2) = (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanDown) := pow_two q11EdgeS002G001082E0AtanDown
  have hBridge10 : (q11EdgeS002G001082E0AtanDown ^ 2) = N3.frac (4291161214817549009961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1455037392790185104135416971671971385116628700347622735356880196136058279112068481469279869258761477126825801 : Int) * (4291161214817549009961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082E0AtanP5 * (q11EdgeS002G001082E0AtanDown ^ 2)) = N3.frac (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082E0AtanP5 * (q11EdgeS002G001082E0AtanDown ^ 2)) = q11EdgeS002G001082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082E0AtanDown ^ 2) 5 q11EdgeS002G001082E0AtanP5 q11EdgeS002G001082E0AtanP6 q11EdgeS002G001082E0AtanP5_exact hBridge19
def q11EdgeS002G001082E0AtanSeries : QI := ⟨((1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Rat) / (5005 * 2 ^ 520)), ((1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G001082E0AtanShifted : QI := ⟨((1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Rat) / (5005 * 2 ^ 520)), ((1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G001082E0AtanPositive : QI := ⟨((495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423 : Rat) / (95462799072265625 * 2 ^ 520)), ((495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G001082E0AtanValue : QI := ⟨((1661679213129 : Rat) / 1099511627776), ((1661679213131 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1635d525a03e5e22 : q11EdgeS002G001082E0AtanSeries.lo = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1dca565e40d48912 : q11EdgeS002G001082E0AtanSeries.hi = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanSeries_exact : atser q11EdgeS002G001082E0AtanRatio = q11EdgeS002G001082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082E0AtanRatio q11EdgeS002G001082E0AtanDown q11EdgeS002G001082E0AtanUp q11EdgeS002G001082E0AtanH0 q11EdgeS002G001082E0AtanP6 q11EdgeS002G001082E0AtanSeries
    q11EdgeS002G001082E0AtanDown_exact q11EdgeS002G001082E0AtanUp_exact q11EdgeS002G001082E0AtanH0_exact q11EdgeS002G001082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E0AtanDown = N3.frac (65506955469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082E0AtanUp = N3.frac (32753477735) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082E0AtanH0 = N3.frac (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0550c028a0464583
  have hBridge7 : q11EdgeS002G001082E0AtanP6 = N3.frac (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2d5436c8b79a6e50
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (65506955469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65506955469 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (65506955469 : Int) * (992992415938762564110686710119333057132651321190447332238264901399637622401996842241921123495570369261005234564812459319557 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (65047909971955245118163011906797262249568222923126649461121866993811737503424643961420145161834777797936556338813069366982594439807233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanH0) = N3.frac (65047909971955245118163011906797262249568222923126649461121866993811737503424643961420145161834777797936556338813069366982594439807233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (65506955469 : Int) * (6243800026050489938678302823839940170796670934126168643555267849534718068530016570733920500666230612072111000735764794442060803761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (409012330263830484358632123797779912352001777135249561760959064859838168884665485788899018884928953537092389142022770625174015772562174718909 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanP6) = N3.frac (409012330263830484358632123797779912352001777135249561760959064859838168884665485788899018884928953537092389142022770625174015772562174718909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (409012330263830484358632123797779912352001777135249561760959064859838168884665485788899018884928953537092389142022770625174015772562174718909 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (409012330263830484358632123797779912352001777135249561760959064859838168884665485788899018884928953537092389142022770625174015772562174718909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanP6) / (13 : Rat)) = N3.frac (409012330263830484358632123797779912352001777135249561760959064859838168884665485788899018884928953537092389142022770625174015772562174718909) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((65047909971955245118163011906797262249568222923126649461121866993811737503424643961420145161834777797936556338813069366982594439807233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (409012330263830484358632123797779912352001777135249561760959064859838168884665485788899018884928953537092389142022770625174015772562174718909 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanH0) - ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanP6) / (13 : Rat))) = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((65047909971955245118163011906797262249568222923126649461121866993811737503424643961420145161834777797936556338813069366982594439807233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (409012330263830484358632123797779912352001777135249561760959064859838168884665485788899018884928953537092389142022770625174015772562174718909 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1022295272401840021926938122334741603758070305880270727464472536163323192416888829546594526925633970327237050181757687072694224192482508889212991775268376203069 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanH0) + ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanP6) / (13 : Rat))) = N3.frac (1022295272401840021926938122334741603758070305880270727464472536163323192416888829546594526925633970327237050181757687072694224192482508889212991775268376203069) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32753477735 : Int) * 1099511627776 - (65506955469 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G001082E0AtanUp - q11EdgeS002G001082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1022295272401840021926938122334741603758070305880270727464472536163323192416888829546594526925633970327237050181757687072694224192482508889212991775268376203069 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanH0) + ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G001082E0AtanUp - q11EdgeS002G001082E0AtanDown)) = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082E0AtanSeries.lo = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1635d525a03e5e22
  have hBridge52 : q11EdgeS002G001082E0AtanSeries.hi = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dca565e40d48912
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanH0) - ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanP6) / (13 : Rat))) = q11EdgeS002G001082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanH0) + ((q11EdgeS002G001082E0AtanDown * q11EdgeS002G001082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G001082E0AtanUp - q11EdgeS002G001082E0AtanDown)) = q11EdgeS002G001082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d77965906b97bd55 : q11EdgeS002G001082E0AtanShifted.lo = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6aaec4b44136aa2f : q11EdgeS002G001082E0AtanShifted.hi = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanShifted_exact : atanS q11EdgeS002G001082E0AtanReduced = q11EdgeS002G001082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082E0AtanReduced q11EdgeS002G001082E0AtanRatio q11EdgeS002G001082E0AtanIndex q11EdgeS002G001082E0AtanSeries q11EdgeS002G001082E0AtanShifted
    q11EdgeS002G001082E0AtanIndex_exact q11EdgeS002G001082E0AtanRatio_exact q11EdgeS002G001082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E0AtanSeries.lo = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1635d525a03e5e22
  have hBridge5 : q11EdgeS002G001082E0AtanSeries.hi = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dca565e40d48912
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082E0AtanSeries.lo) = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082E0AtanSeries.hi) = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082E0AtanShifted.lo = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d77965906b97bd55
  have hBridge17 : q11EdgeS002G001082E0AtanShifted.hi = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aaec4b44136aa2f
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082E0AtanSeries.lo) = q11EdgeS002G001082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082E0AtanSeries.hi) = q11EdgeS002G001082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06a4bc83b25546c2 : q11EdgeS002G001082E0AtanPositive.lo = N3.frac (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32f9792eefffb03d : q11EdgeS002G001082E0AtanPositive.hi = N3.frac (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082E0AtanPositive_exact : atanP q11EdgeS002G001082E0AtanMagnitude = q11EdgeS002G001082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082E0AtanMagnitude q11EdgeS002G001082E0AtanReduced q11EdgeS002G001082E0AtanShifted q11EdgeS002G001082E0AtanPositive
    q11EdgeS002G001082E0AtanReduced_exact q11EdgeS002G001082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E0AtanMagnitude = N3.frac (255937400695337121023) (15248297050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15248297050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15248297049999999999 rfl
  have hInt7 : (1 : Int) * 15248297050000000000 < (255937400695337121023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240689103645337121022 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082E0AtanShifted.lo = N3.frac (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d77965906b97bd55
  have hBridge24 : q11EdgeS002G001082E0AtanShifted.hi = N3.frac (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6aaec4b44136aa2f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1022295272417464373421269663452806497893185103240542461168510716773373272999813815099387453854336102373069827497412620862956864340074226007487829643226358533949 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082E0AtanShifted.hi) = N3.frac (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1022295272401839706987443819185268647611334981589738216423104142021160636478408887471204485733209912874992508786463463511554584834949127505220846902393842643139 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082E0AtanShifted.lo) = N3.frac (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082E0AtanPositive.lo = N3.frac (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06a4bc83b25546c2
  have hBridge46 : q11EdgeS002G001082E0AtanPositive.hi = N3.frac (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32f9792eefffb03d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082E0AtanShifted.hi) = q11EdgeS002G001082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082E0AtanShifted.lo) = q11EdgeS002G001082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082E0AtanValue_exact : atanI q11EdgeS002G001082E0AtanArgument = q11EdgeS002G001082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082E0AtanArgument q11EdgeS002G001082E0AtanMagnitude q11EdgeS002G001082E0AtanPositive q11EdgeS002G001082E0AtanValue
    q11EdgeS002G001082E0AtanMagnitude_exact q11EdgeS002G001082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E0AtanArgument = N3.frac (255937400695337121023) (15248297050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (15248297050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15248297049999999999 rfl
  have hInt7 : (0 : Int) * 15248297050000000000 ≤ (255937400695337121023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255937400695337121023 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082E0AtanPositive.lo = N3.frac (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06a4bc83b25546c2
  have hBridge10 : q11EdgeS002G001082E0AtanPositive.hi = N3.frac (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32f9792eefffb03d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1661679213129 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 230700671732638427695006168181034564723405028370690873980367269388109335464940868830999231436666303616013015355910876561045083587674395751587941734631766008901416527748661248 rfl
  have hInt13 : (495198442397360824855469446284507374324149457070774409131200146057913679745283026938889246659733551604731470632549994734608106230075353797634128954725147268287759212770562423 : Int) * 1099511627776 < ((1661679213129 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 96965728117765373493314120471408110413480840438219911446910196558313657555167054112816104805156702514790741725257886546977563792568732093050243877064771591098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G001082E0AtanPositive.lo) = N3.frac (1661679213129) 1099511627776 := root129_rdn_cert (1661679213129 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1661679213131 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 230707278293907079415337089148756971266260530616395705268699574396602741571604392799607944053305639094251629855650378758005308357025931524593597372853969087319828135344603135 rfl
  have hInt17 : (495198442397658841718714869124433561922197879987173605324446804076889047204703291214654514550728374313820003008166556766746085729919161070325025401252227239534761481161076361 : Int) * 1099511627776 ≤ (1661679213131 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 96959121556496721772983199503685703870625338192515080158577891549820251448503530144207392188517367036552127225518384350017339023217196320044588238842568512680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G001082E0AtanPositive.hi) = N3.frac (1661679213131) 1099511627776 := root129_rup_cert (1661679213131 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082E0AtanValue.lo = N3.frac (1661679213129) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G001082E0AtanValue.hi = N3.frac (1661679213131) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1661679213129 : Int) * 1099511627776 = (1661679213129 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082E0AtanPositive.lo) = q11EdgeS002G001082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1661679213131 : Int) * 1099511627776 = (1661679213131 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082E0AtanPositive.hi) = q11EdgeS002G001082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082E0 : EV := ⟨⟨((-45071445265 : Rat) / 549755813888), ((-22535722557 : Rat) / 274877906944)⟩, ⟨((240724031351 : Rat) / 274877906944), ((1925792251059 : Rat) / 2199023255552)⟩, ⟨((1661679213129 : Rat) / 1099511627776), ((1661679213131 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G001082E0AtU_exact : edge q11EdgeS002G001082E0U q11EdgeS002G001082Y = q11EdgeS002G001082E0 := by
  refine q11Edge082_exact q11EdgeS002G001082E0U q11EdgeS002G001082Y q11EdgeS002G001082E0LogArgument q11EdgeS002G001082E0AtanArgument q11EdgeS002G001082E0LogValue q11EdgeS002G001082E0AtanValue q11EdgeS002G001082E0
    q11EdgeS002G001082E0LogArgument_exact q11EdgeS002G001082E0AtanArgument_exact q11EdgeS002G001082E0LogValue_exact q11EdgeS002G001082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082E0U = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (5019588331019675845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019588331019675844999 rfl
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (12029057832680844688081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029057832680844688081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082E0LogValue.lo = N3.frac (240724031351) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G001082E0LogValue.hi = N3.frac (1925792251059) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (240724031351 : Int) * (274877906944 : Int) = (240724031351 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.lo) = N3.frac (240724031351) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1925792251059 : Int) * (2199023255552 : Int) = (1925792251059 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.hi) = N3.frac (1925792251059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082E0AtanValue.lo = N3.frac (1661679213129) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G001082E0AtanValue.hi = N3.frac (1661679213131) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((240724031351 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-34153875593 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.lo) - (1 : Rat)) = N3.frac (-34153875593) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12029057832680844688081 : Int) * (-34153875593 : Int) * (1379773934151214725554954567680000 : Int) = (-410838944718383779150873363907033 : Int) * 5019588331019675845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.lo) - (1 : Rat))) = N3.frac (-410838944718383779150873363907033) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (1661679213129 : Int) * (8623587088445092034718466048 : Int) = (1860743089764466941506484375 : Int) * 1003917666203935169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.lo) = N3.frac (1860743089764466941506484375) (8623587088445092034718466048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379773934151214725554954567680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-410838944718383779150873363907033 : Int) * 8623587088445092034718466048 + (1860743089764466941506484375 : Int) * 1379773934151214725554954567680000) * (1379773934151214725554954567680000 : Int) = (-113120050356069068509835863907033 : Int) * 1379773934151214725554954567680000 * 8623587088445092034718466048 := rfl
  have hBridge57 : ((q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.lo)) = N3.frac (-113120050356069068509835863907033) (1379773934151214725554954567680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1925792251059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-273231004493 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.hi) - (1 : Rat)) = N3.frac (-273231004493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12029057832680844688081 : Int) * (-273231004493 : Int) * (11038191473209717804439636541440000 : Int) = (-3286711554727776717204094894547933 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3286711554727776717204094894547933) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (1661679213131 : Int) * (8623587088445092034718466048 : Int) = (1860743089766706535135703125 : Int) * 1003917666203935169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.hi) = N3.frac (1860743089766706535135703125) (8623587088445092034718466048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3286711554727776717204094894547933 : Int) * 8623587088445092034718466048 + (1860743089766706535135703125 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (-904960399826392352230394894547933 : Int) * 11038191473209717804439636541440000 * 8623587088445092034718466048 := rfl
  have hBridge77 : ((q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.hi)) = N3.frac (-904960399826392352230394894547933) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379773934151214725554954567680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-90142890530 : Int) * 1379773934151214725554954567680000 ≤ (-113120050356069068509835863907033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1235787554290569702496655105851392 rfl
  have hInt80 : (-113120050356069068509835863907033 : Int) * 1099511627776 < ((-90142890530 : Int)+1) * 1379773934151214725554954567680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143986379860645023058299461828607 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.lo))) = N3.frac (-90142890530) 1099511627776 := root129_rdn_cert (-90142890530 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-90142890228 : Int)-1) * 11038191473209717804439636541440000 < (-904960399826392352230394894547933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10290943335190010924005449103572991 rfl
  have hInt84 : (-904960399826392352230394894547933 : Int) * 1099511627776 ≤ (-90142890228 : Int) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 747248138019706880434187437867008 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.hi))) = N3.frac (-90142890228) 1099511627776 := root129_rup_cert (-90142890228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082E0.g.lo = N3.frac (-45071445265) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-90142890530 : Int) * 549755813888 = (-45071445265 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.lo))) = q11EdgeS002G001082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082E0.g.hi = N3.frac (-22535722557) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-90142890228 : Int) * 274877906944 = (-22535722557 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082E0AtanValue.hi))) = q11EdgeS002G001082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082E0.l.lo = N3.frac (240724031351) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (240724031351 : Int) * 274877906944 = (240724031351 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.lo) = q11EdgeS002G001082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082E0.l.hi = N3.frac (1925792251059) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1925792251059 : Int) * 2199023255552 = (1925792251059 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082E0LogValue.hi) = q11EdgeS002G001082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082E0.a.lo = N3.frac (1661679213129) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1661679213129 : Int) * 1099511627776 = (1661679213129 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G001082E0AtanValue.lo = q11EdgeS002G001082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082E0.a.hi = N3.frac (1661679213131) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1661679213131 : Int) * 1099511627776 = (1661679213131 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G001082E0AtanValue.hi = q11EdgeS002G001082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082E0_exact : edge (q11EdgeS002G001082X) q11EdgeS002G001082Y = q11EdgeS002G001082E0 := by
  rw [q11EdgeS002G001082E0U_exact]
  exact q11EdgeS002G001082E0AtU_exact

end Li2Lean.P0.Q11Data
end
