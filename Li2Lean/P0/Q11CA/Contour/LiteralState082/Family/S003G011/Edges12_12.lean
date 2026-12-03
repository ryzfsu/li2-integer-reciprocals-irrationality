/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G011.Coordinates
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
def q11EdgeS003G011082F03U : Rat := ((116141631860361939861 : Rat) / 19764773452254445000)
def q11EdgeS003G011082F03LogArgument : Rat := ((13512797017124705550230839768382980699321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082F03AtanArgument : Rat := ((116141631860361939861 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082F03U_exact : q11EdgeS003G011082X + frequencyEdge 3 = q11EdgeS003G011082F03U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 2 + (7 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (116141631860361939861 : Int) * 19764773452254445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G011082X + frequencyEdge 3) = N3.frac (116141631860361939861) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082F03U = N3.frac (116141631860361939861) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (116141631860361939861 : Int) * 19764773452254445000 = (116141631860361939861 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X + frequencyEdge 3) = q11EdgeS003G011082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082F03LogArgument_exact : q11EdgeS003G011082F03U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082F03LogArgument := by
  have hBridge1 : q11EdgeS003G011082F03U = N3.frac (116141631860361939861) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (116141631860361939861 : Int) * (116141631860361939861 : Int) * (390646269618942091866053022258025000000 : Int) = (13488878651187839631783574143382980699321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082F03U * q11EdgeS003G011082F03U) = N3.frac (13488878651187839631783574143382980699321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03U ^ 2) = (q11EdgeS003G011082F03U * q11EdgeS003G011082F03U) := pow_two q11EdgeS003G011082F03U
  have hBridge8 : (q11EdgeS003G011082F03U ^ 2) = N3.frac (13488878651187839631783574143382980699321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt10 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (978128129375000 : Int) * (978128129375000 : Int) * (15625850784757683674642120890321 : Int) = (956734637474636737890625000000 : Int) * 3952954690450889 * 3952954690450889 := rfl
  have hBridge14 : (q11EdgeS003G011082Y * q11EdgeS003G011082Y) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G011082Y ^ 2) = (q11EdgeS003G011082Y * q11EdgeS003G011082Y) := pow_two q11EdgeS003G011082Y
  have hBridge16 : (q11EdgeS003G011082Y ^ 2) = N3.frac (956734637474636737890625000000) (15625850784757683674642120890321) := hBridge15.trans hBridge14
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15625850784757683674642120890321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13488878651187839631783574143382980699321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (13512797017124705550230839768382980699321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082F03U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (13512797017124705550230839768382980699321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082F03LogArgument = N3.frac (13512797017124705550230839768382980699321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13512797017124705550230839768382980699321 : Int) * 390646269618942091866053022258025000000 = (13512797017124705550230839768382980699321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082F03U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082F03AtanArgument_exact : q11EdgeS003G011082F03U / q11EdgeS003G011082Y = q11EdgeS003G011082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G011082F03U = N3.frac (116141631860361939861) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (116141631860361939861 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (116141631860361939861 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082F03U / q11EdgeS003G011082Y) = N3.frac (116141631860361939861) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082F03AtanArgument = N3.frac (116141631860361939861) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (116141631860361939861 : Int) * 4890640646875000000 = (116141631860361939861 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082F03U / q11EdgeS003G011082Y) = q11EdgeS003G011082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082F03LogK : Int := 5
def q11EdgeS003G011082F03LogDown : Rat := ((1188533479613 : Rat) / 1099511627776)
def q11EdgeS003G011082F03LogUp : Rat := ((594266739807 : Rat) / 549755813888)
def q11EdgeS003G011082F03LogY : Rat := ((89021851837 : Rat) / 2288045107389)
theorem q11EdgeS003G011082F03LogK_exact : logRed q11EdgeS003G011082F03LogArgument = q11EdgeS003G011082F03LogK := by
  have hBridge1 : q11EdgeS003G011082F03LogArgument = N3.frac (13512797017124705550230839768382980699321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (106193669734159181485302345581031755081 : Int) * 13512797017124705550230839768382980699321 + (-3673332155509956815030570031883782579175 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082F03LogArgument.num = (13512797017124705550230839768382980699321 : Int) ∧ q11EdgeS003G011082F03LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (106193669734159181485302345581031755081) (-3673332155509956815030570031883782579175) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 13512797017124705550230839768382980699321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13512797017124705550230839768382980699321 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13512797017124705550230839768382980699321 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 390646269618942091866053022258025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390646269618942091866053022258025000000 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390646269618942091866053022258025000000 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12500680627806146939713696712256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13512797017124705550230839768382980699321 : Int) * 1 * (12500680627806146939713696712256800000000 : Int) = (13512797017124705550230839768382980699321 : Int) * 390646269618942091866053022258025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082F03LogArgument / pow2z (5 : Int)) = N3.frac (13512797017124705550230839768382980699321) (12500680627806146939713696712256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12500680627806146939713696712256800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500680627806146939713696712256799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13512797017124705550230839768382980699321 : Int) * 3 ≤ (4 : Int) * 12500680627806146939713696712256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9464331459850471108162267543878257902037 rfl
  have hBridge42 : (q11EdgeS003G011082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12500680627806146939713696712256800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500680627806146939713696712256799999999 rfl
  have hInt45 : (2 : Int) * 12500680627806146939713696712256800000000 ≤ (13512797017124705550230839768382980699321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15537029795761822771265125880635342097963 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G011082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 128 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G011082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13512797017124705550230839768382980699321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G011082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G011082F03LogDown_exact : rdn (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK) = q11EdgeS003G011082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogArgument = N3.frac (13512797017124705550230839768382980699321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500680627806146939713696712256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13512797017124705550230839768382980699321 : Int) * 1 * (12500680627806146939713696712256800000000 : Int) = (13512797017124705550230839768382980699321 : Int) * 390646269618942091866053022258025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK) = N3.frac (13512797017124705550230839768382980699321) (12500680627806146939713696712256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500680627806146939713696712256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1188533479613 : Int) * 12500680627806146939713696712256800000000 ≤ (13512797017124705550230839768382980699321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8201162030721074876273398064605127940096 rfl
  have hInt18 : (13512797017124705550230839768382980699321 : Int) * 1099511627776 < ((1188533479613 : Int)+1) * 12500680627806146939713696712256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4299518597085072063440298647651672059903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK)) = N3.frac (1188533479613) 1099511627776 := root129_rdn_cert (1188533479613 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F03LogDown = N3.frac (1188533479613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1188533479613 : Int) * 1099511627776 = (1188533479613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK)) = q11EdgeS003G011082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F03LogUp_exact : rup (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK) = q11EdgeS003G011082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G011082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogArgument = N3.frac (13512797017124705550230839768382980699321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12500680627806146939713696712256800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13512797017124705550230839768382980699321 : Int) * 1 * (12500680627806146939713696712256800000000 : Int) = (13512797017124705550230839768382980699321 : Int) * 390646269618942091866053022258025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK) = N3.frac (13512797017124705550230839768382980699321) (12500680627806146939713696712256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12500680627806146939713696712256800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1188533479614 : Int)-1) * 12500680627806146939713696712256800000000 < (13512797017124705550230839768382980699321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8201162030721074876273398064605127940095 rfl
  have hInt18 : (13512797017124705550230839768382980699321 : Int) * 1099511627776 ≤ (1188533479614 : Int) * 12500680627806146939713696712256800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4299518597085072063440298647651672059904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK)) = N3.frac (1188533479614) 1099511627776 := root129_rup_cert (1188533479614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F03LogUp = N3.frac (594266739807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1188533479614 : Int) * 549755813888 = (594266739807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082F03LogArgument / pow2z q11EdgeS003G011082F03LogK)) = q11EdgeS003G011082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F03LogY_exact : logCoordinate q11EdgeS003G011082F03LogDown = q11EdgeS003G011082F03LogY := by
  have hBridge1 : q11EdgeS003G011082F03LogDown = N3.frac (1188533479613) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1188533479613 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (89021851837 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082F03LogDown - (1 : Rat)) = N3.frac (89021851837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1188533479613 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2288045107389 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082F03LogDown + (1 : Rat)) = N3.frac (2288045107389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89021851837 : Int) * 1099511627776 * (2288045107389 : Int) = (89021851837 : Int) * 1099511627776 * (2288045107389 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082F03LogDown - (1 : Rat)) / (q11EdgeS003G011082F03LogDown + (1 : Rat))) = N3.frac (89021851837) (2288045107389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082F03LogDown = ((q11EdgeS003G011082F03LogDown - (1 : Rat)) / (q11EdgeS003G011082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082F03LogDown = N3.frac (89021851837) (2288045107389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt23 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (89021851837 : Int) * 2288045107389 = (89021851837 : Int) * 2288045107389 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082F03LogDown = q11EdgeS003G011082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082F03LogH0 : Rat := ((504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044 : Rat) / 504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795)
def q11EdgeS003G011082F03LogH1 : Rat := ((32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721 : Rat) / 96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395)
def q11EdgeS003G011082F03LogH2 : Rat := ((3686607087537133165955666474485612066203542313784559216038326132427293595424 : Rat) / 18413102345249071990057774632899361761759540611530687899922170196442281418995)
def q11EdgeS003G011082F03LogH3 : Rat := ((100610063603549167185998654656912459162495916094925 : Rat) / 703441196186230513274595003433520696422968251410719)
def q11EdgeS003G011082F03LogH4 : Rat := ((2135480687364983147734876 : Rat) / 19195551515971381988790177)
def q11EdgeS003G011082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F03LogP1 : Rat := ((7924890104488780274569 : Rat) / 5235150413446740542397321)
def q11EdgeS003G011082F03LogP2 : Rat := ((62803883168224190738163448087159747028135761 : Rat) / 27406799851411578439269935198708598561933827977041)
def q11EdgeS003G011082F03LogP3 : Rat := ((497713872243329355693243982445597365633258220913185923029787762009 : Rat) / 143478719573369392130320321814800221520204212557381983635757170361887907161)
def q11EdgeS003G011082F03LogP4 : Rat := ((3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121 : Rat) / 751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681)
def q11EdgeS003G011082F03LogP5 : Rat := ((31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849 : Rat) / 3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601)
def q11EdgeS003G011082F03LogP6 : Rat := ((247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081 : Rat) / 20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921)
theorem q11EdgeS003G011082F03LogH6_exact : hsum (q11EdgeS003G011082F03LogY ^ 2) 6 0 = q11EdgeS003G011082F03LogH6 := by
  have hBridge1 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt2 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge6 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge8 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082F03LogH5_exact : hsum (q11EdgeS003G011082F03LogY ^ 2) 5 1 = q11EdgeS003G011082F03LogH5 := by
  have hBridge1 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt2 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge6 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge8 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7924890104488780274569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5235150413446740542397321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH6)) = q11EdgeS003G011082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 5 0 q11EdgeS003G011082F03LogH6 q11EdgeS003G011082F03LogH5 q11EdgeS003G011082F03LogH6_exact hBridge32
theorem q11EdgeS003G011082F03LogH4_exact : hsum (q11EdgeS003G011082F03LogY ^ 2) 4 2 = q11EdgeS003G011082F03LogH4 := by
  have hBridge1 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt2 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge6 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge8 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogH4 = N3.frac (2135480687364983147734876) (19195551515971381988790177) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57586654547914145966370531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7924890104488780274569 : Int) * (1 : Int) * (57586654547914145966370531 : Int) = (7924890104488780274569 : Int) * 5235150413446740542397321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH5) = N3.frac (7924890104488780274569) (57586654547914145966370531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57586654547914145966370531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19195551515971381988790177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57586654547914145966370531 + (7924890104488780274569 : Int) * 9) * (19195551515971381988790177 : Int) = (2135480687364983147734876 : Int) * 9 * 57586654547914145966370531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH5)) = N3.frac (2135480687364983147734876) (19195551515971381988790177) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19195551515971381988790177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19195551515971381988790177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2135480687364983147734876 : Int) * 19195551515971381988790177 = (2135480687364983147734876 : Int) * 19195551515971381988790177 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH5)) = q11EdgeS003G011082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 4 1 q11EdgeS003G011082F03LogH5 q11EdgeS003G011082F03LogH4 q11EdgeS003G011082F03LogH5_exact hBridge32
theorem q11EdgeS003G011082F03LogH3_exact : hsum (q11EdgeS003G011082F03LogY ^ 2) 3 3 = q11EdgeS003G011082F03LogH3 := by
  have hBridge1 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt2 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge6 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge8 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogH3 = N3.frac (100610063603549167185998654656912459162495916094925) (703441196186230513274595003433520696422968251410719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F03LogH4 = N3.frac (2135480687364983147734876) (19195551515971381988790177) := rfl
  have hInt19 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19195551515971381988790177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100491599455175787610656429061931528060424035915817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7924890104488780274569 : Int) * (2135480687364983147734876 : Int) * (100491599455175787610656429061931528060424035915817 : Int) = (16923449767625653620317942140133014581697168444 : Int) * 5235150413446740542397321 * 19195551515971381988790177 := rfl
  have hBridge23 : ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH4) = N3.frac (16923449767625653620317942140133014581697168444) (100491599455175787610656429061931528060424035915817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100491599455175787610656429061931528060424035915817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (703441196186230513274595003433520696422968251410719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100491599455175787610656429061931528060424035915817 + (16923449767625653620317942140133014581697168444 : Int) * 7) * (703441196186230513274595003433520696422968251410719 : Int) = (100610063603549167185998654656912459162495916094925 : Int) * 7 * 100491599455175787610656429061931528060424035915817 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH4)) = N3.frac (100610063603549167185998654656912459162495916094925) (703441196186230513274595003433520696422968251410719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (703441196186230513274595003433520696422968251410719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (703441196186230513274595003433520696422968251410719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100610063603549167185998654656912459162495916094925 : Int) * 703441196186230513274595003433520696422968251410719 = (100610063603549167185998654656912459162495916094925 : Int) * 703441196186230513274595003433520696422968251410719 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH4)) = q11EdgeS003G011082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 3 2 q11EdgeS003G011082F03LogH4 q11EdgeS003G011082F03LogH3 q11EdgeS003G011082F03LogH4_exact hBridge32
theorem q11EdgeS003G011082F03LogH2_exact : hsum (q11EdgeS003G011082F03LogY ^ 2) 2 4 = q11EdgeS003G011082F03LogH2 := by
  have hBridge1 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt2 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge6 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge8 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogH2 = N3.frac (3686607087537133165955666474485612066203542313784559216038326132427293595424) (18413102345249071990057774632899361761759540611530687899922170196442281418995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F03LogH3 = N3.frac (100610063603549167185998654656912459162495916094925) (703441196186230513274595003433520696422968251410719) := rfl
  have hInt19 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (703441196186230513274595003433520696422968251410719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3682620469049814398011554926579872352351908122306137579984434039288456283799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7924890104488780274569 : Int) * (100610063603549167185998654656912459162495916094925 : Int) * (3682620469049814398011554926579872352351908122306137579984434039288456283799 : Int) = (797323697463753588822309581147942770326838295684327210778418627767462325 : Int) * 5235150413446740542397321 * 703441196186230513274595003433520696422968251410719 := rfl
  have hBridge23 : ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH3) = N3.frac (797323697463753588822309581147942770326838295684327210778418627767462325) (3682620469049814398011554926579872352351908122306137579984434039288456283799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3682620469049814398011554926579872352351908122306137579984434039288456283799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18413102345249071990057774632899361761759540611530687899922170196442281418995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3682620469049814398011554926579872352351908122306137579984434039288456283799 + (797323697463753588822309581147942770326838295684327210778418627767462325 : Int) * 5) * (18413102345249071990057774632899361761759540611530687899922170196442281418995 : Int) = (3686607087537133165955666474485612066203542313784559216038326132427293595424 : Int) * 5 * 3682620469049814398011554926579872352351908122306137579984434039288456283799 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH3)) = N3.frac (3686607087537133165955666474485612066203542313784559216038326132427293595424) (18413102345249071990057774632899361761759540611530687899922170196442281418995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18413102345249071990057774632899361761759540611530687899922170196442281418995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18413102345249071990057774632899361761759540611530687899922170196442281418995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3686607087537133165955666474485612066203542313784559216038326132427293595424 : Int) * 18413102345249071990057774632899361761759540611530687899922170196442281418995 = (3686607087537133165955666474485612066203542313784559216038326132427293595424 : Int) * 18413102345249071990057774632899361761759540611530687899922170196442281418995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH3)) = q11EdgeS003G011082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 2 3 q11EdgeS003G011082F03LogH3 q11EdgeS003G011082F03LogH2 q11EdgeS003G011082F03LogH3_exact hBridge32
theorem q11EdgeS003G011082F03LogH1_exact : hsum (q11EdgeS003G011082F03LogY ^ 2) 1 5 = q11EdgeS003G011082F03LogH1 := by
  have hBridge1 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt2 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge6 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge8 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogH1 = N3.frac (32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721) (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F03LogH2 = N3.frac (3686607087537133165955666474485612066203542313784559216038326132427293595424) (18413102345249071990057774632899361761759540611530687899922170196442281418995) := rfl
  have hInt19 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18413102345249071990057774632899361761759540611530687899922170196442281418995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7924890104488780274569 : Int) * (3686607087537133165955666474485612066203542313784559216038326132427293595424 : Int) * (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) = (29215956027161229183886672313214522456519911031015502936756155258725504949313217702096917921972256 : Int) * 5235150413446740542397321 * 18413102345249071990057774632899361761759540611530687899922170196442281418995 := rfl
  have hBridge23 : ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH2) = N3.frac (29215956027161229183886672313214522456519911031015502936756155258725504949313217702096917921972256) (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 + (29215956027161229183886672313214522456519911031015502936756155258725504949313217702096917921972256 : Int) * 3) * (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) = (32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721 : Int) * 3 * 96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH2)) = N3.frac (32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721) (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721 : Int) * 96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 = (32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721 : Int) * 96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH2)) = q11EdgeS003G011082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 1 4 q11EdgeS003G011082F03LogH2 q11EdgeS003G011082F03LogH1 q11EdgeS003G011082F03LogH2_exact hBridge32
theorem q11EdgeS003G011082F03LogH0_exact : hsum (q11EdgeS003G011082F03LogY ^ 2) 0 6 = q11EdgeS003G011082F03LogH0 := by
  have hBridge1 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt2 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge6 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge8 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F03LogH0 = N3.frac (504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044) (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F03LogH1 = N3.frac (32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721) (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395) := rfl
  have hInt19 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7924890104488780274569 : Int) * (32161002741216436944367768187658598688286161117352979730424071278298444578207229268500096614910809721 : Int) * (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) = (254872412374302677812826256349665596788183892343154504815533071459904942558640465843257333502188785046819034018876494285249 : Int) * 5235150413446740542397321 * 96395360355567827145551644546036152497488923618965892682461945369119157219773748152393999090966512395 := rfl
  have hBridge23 : ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH1) = N3.frac (254872412374302677812826256349665596788183892343154504815533071459904942558640465843257333502188785046819034018876494285249) (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 + (254872412374302677812826256349665596788183892343154504815533071459904942558640465843257333502188785046819034018876494285249 : Int) * 1) * (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) = (504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044 : Int) * 1 * 504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH1)) = N3.frac (504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044) (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044 : Int) * 504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 = (504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044 : Int) * 504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F03LogY ^ 2) * q11EdgeS003G011082F03LogH1)) = q11EdgeS003G011082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 0 5 q11EdgeS003G011082F03LogH1 q11EdgeS003G011082F03LogH0 q11EdgeS003G011082F03LogH1_exact hBridge32
theorem q11EdgeS003G011082F03LogP0_exact : (q11EdgeS003G011082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F03LogP0 := by
  have hBridge1 : q11EdgeS003G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082F03LogP1_exact : (q11EdgeS003G011082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F03LogP1 := by
  have hBridge1 : q11EdgeS003G011082F03LogP1 = N3.frac (7924890104488780274569) (5235150413446740542397321) := rfl
  have hBridge2 : q11EdgeS003G011082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt4 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge8 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge10 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7924890104488780274569 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 1 * 5235150413446740542397321 := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogP0 * (q11EdgeS003G011082F03LogY ^ 2)) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7924890104488780274569 : Int) * 5235150413446740542397321 = (7924890104488780274569 : Int) * 5235150413446740542397321 := rfl
  have hBridge19 : (q11EdgeS003G011082F03LogP0 * (q11EdgeS003G011082F03LogY ^ 2)) = q11EdgeS003G011082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 0 q11EdgeS003G011082F03LogP0 q11EdgeS003G011082F03LogP1 q11EdgeS003G011082F03LogP0_exact hBridge19
theorem q11EdgeS003G011082F03LogP2_exact : (q11EdgeS003G011082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F03LogP2 := by
  have hBridge1 : q11EdgeS003G011082F03LogP2 = N3.frac (62803883168224190738163448087159747028135761) (27406799851411578439269935198708598561933827977041) := rfl
  have hBridge2 : q11EdgeS003G011082F03LogP1 = N3.frac (7924890104488780274569) (5235150413446740542397321) := rfl
  have hBridge3 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt4 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge8 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge10 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge9.trans hBridge8
  have hInt11 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27406799851411578439269935198708598561933827977041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7924890104488780274569 : Int) * (7924890104488780274569 : Int) * (27406799851411578439269935198708598561933827977041 : Int) = (62803883168224190738163448087159747028135761 : Int) * 5235150413446740542397321 * 5235150413446740542397321 := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogP1 * (q11EdgeS003G011082F03LogY ^ 2)) = N3.frac (62803883168224190738163448087159747028135761) (27406799851411578439269935198708598561933827977041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27406799851411578439269935198708598561933827977041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27406799851411578439269935198708598561933827977041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62803883168224190738163448087159747028135761 : Int) * 27406799851411578439269935198708598561933827977041 = (62803883168224190738163448087159747028135761 : Int) * 27406799851411578439269935198708598561933827977041 := rfl
  have hBridge19 : (q11EdgeS003G011082F03LogP1 * (q11EdgeS003G011082F03LogY ^ 2)) = q11EdgeS003G011082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 1 q11EdgeS003G011082F03LogP1 q11EdgeS003G011082F03LogP2 q11EdgeS003G011082F03LogP1_exact hBridge19
theorem q11EdgeS003G011082F03LogP3_exact : (q11EdgeS003G011082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F03LogP3 := by
  have hBridge1 : q11EdgeS003G011082F03LogP3 = N3.frac (497713872243329355693243982445597365633258220913185923029787762009) (143478719573369392130320321814800221520204212557381983635757170361887907161) := rfl
  have hBridge2 : q11EdgeS003G011082F03LogP2 = N3.frac (62803883168224190738163448087159747028135761) (27406799851411578439269935198708598561933827977041) := rfl
  have hBridge3 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt4 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge8 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge10 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge9.trans hBridge8
  have hInt11 : (27406799851411578439269935198708598561933827977041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143478719573369392130320321814800221520204212557381983635757170361887907161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62803883168224190738163448087159747028135761 : Int) * (7924890104488780274569 : Int) * (143478719573369392130320321814800221520204212557381983635757170361887907161 : Int) = (497713872243329355693243982445597365633258220913185923029787762009 : Int) * 27406799851411578439269935198708598561933827977041 * 5235150413446740542397321 := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogP2 * (q11EdgeS003G011082F03LogY ^ 2)) = N3.frac (497713872243329355693243982445597365633258220913185923029787762009) (143478719573369392130320321814800221520204212557381983635757170361887907161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (143478719573369392130320321814800221520204212557381983635757170361887907161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (143478719573369392130320321814800221520204212557381983635757170361887907161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (497713872243329355693243982445597365633258220913185923029787762009 : Int) * 143478719573369392130320321814800221520204212557381983635757170361887907161 = (497713872243329355693243982445597365633258220913185923029787762009 : Int) * 143478719573369392130320321814800221520204212557381983635757170361887907161 := rfl
  have hBridge19 : (q11EdgeS003G011082F03LogP2 * (q11EdgeS003G011082F03LogY ^ 2)) = q11EdgeS003G011082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 2 q11EdgeS003G011082F03LogP2 q11EdgeS003G011082F03LogP3 q11EdgeS003G011082F03LogP2_exact hBridge19
theorem q11EdgeS003G011082F03LogP4_exact : (q11EdgeS003G011082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F03LogP4 := by
  have hBridge1 : q11EdgeS003G011082F03LogP4 = N3.frac (3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121) (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681) := rfl
  have hBridge2 : q11EdgeS003G011082F03LogP3 = N3.frac (497713872243329355693243982445597365633258220913185923029787762009) (143478719573369392130320321814800221520204212557381983635757170361887907161) := rfl
  have hBridge3 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt4 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge8 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge10 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge9.trans hBridge8
  have hInt11 : (143478719573369392130320321814800221520204212557381983635757170361887907161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (497713872243329355693243982445597365633258220913185923029787762009 : Int) * (7924890104488780274569 : Int) * (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 : Int) = (3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121 : Int) * 143478719573369392130320321814800221520204212557381983635757170361887907161 * 5235150413446740542397321 := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogP3 * (q11EdgeS003G011082F03LogY ^ 2)) = N3.frac (3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121) (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121 : Int) * 751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 = (3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121 : Int) * 751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 := rfl
  have hBridge19 : (q11EdgeS003G011082F03LogP3 * (q11EdgeS003G011082F03LogY ^ 2)) = q11EdgeS003G011082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 3 q11EdgeS003G011082F03LogP3 q11EdgeS003G011082F03LogP4 q11EdgeS003G011082F03LogP3_exact hBridge19
theorem q11EdgeS003G011082F03LogP5_exact : (q11EdgeS003G011082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F03LogP5 := by
  have hBridge1 : q11EdgeS003G011082F03LogP5 = N3.frac (31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849) (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601) := rfl
  have hBridge2 : q11EdgeS003G011082F03LogP4 = N3.frac (3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121) (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681) := rfl
  have hBridge3 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt4 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge8 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge10 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge9.trans hBridge8
  have hInt11 : (751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3944327741007953814077980006595105938353543864671000002306894205736476621616555047049121 : Int) * (7924890104488780274569 : Int) * (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 : Int) = (31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849 : Int) * 751132678095333718017285541917164824655757846381552410512690483395733692621613621966706486423115681 * 5235150413446740542397321 := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogP4 * (q11EdgeS003G011082F03LogY ^ 2)) = N3.frac (31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849) (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849 : Int) * 3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 = (31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849 : Int) * 3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 := rfl
  have hBridge19 : (q11EdgeS003G011082F03LogP4 * (q11EdgeS003G011082F03LogY ^ 2)) = q11EdgeS003G011082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 4 q11EdgeS003G011082F03LogP4 q11EdgeS003G011082F03LogP5 q11EdgeS003G011082F03LogP4_exact hBridge19
theorem q11EdgeS003G011082F03LogP6_exact : (q11EdgeS003G011082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F03LogP6 := by
  have hBridge1 : q11EdgeS003G011082F03LogP6 = N3.frac (247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081) (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921) := rfl
  have hBridge2 : q11EdgeS003G011082F03LogP5 = N3.frac (31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849) (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601) := rfl
  have hBridge3 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hInt4 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge8 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge10 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge9.trans hBridge8
  have hInt11 : (3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31258363883574517762715630824633315630890082137821210692033959821995306993757899792903222711331156075610103849 : Int) * (7924890104488780274569 : Int) * (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 : Int) = (247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081 : Int) * 3932292550284143787275679645558007640126847113982492726486954951846355513093820371648146711525854657726938381550757847490601 * 5235150413446740542397321 := rfl
  have hBridge15 : (q11EdgeS003G011082F03LogP5 * (q11EdgeS003G011082F03LogY ^ 2)) = N3.frac (247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081) (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081 : Int) * 20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 = (247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081 : Int) * 20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 := rfl
  have hBridge19 : (q11EdgeS003G011082F03LogP5 * (q11EdgeS003G011082F03LogY ^ 2)) = q11EdgeS003G011082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03LogY ^ 2) 5 q11EdgeS003G011082F03LogP5 q11EdgeS003G011082F03LogP6 q11EdgeS003G011082F03LogP5_exact hBridge19
def q11EdgeS003G011082F03LogPositive : QI := ⟨((1948109189905 : Rat) / 549755813888), ((974054594953 : Rat) / 274877906944)⟩
theorem q11EdgeS003G011082F03LogPositive_exact : logPos q11EdgeS003G011082F03LogArgument q11EdgeS003G011082F03LogK = q11EdgeS003G011082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082F03LogArgument q11EdgeS003G011082F03LogK q11EdgeS003G011082F03LogDown q11EdgeS003G011082F03LogUp q11EdgeS003G011082F03LogY q11EdgeS003G011082F03LogH0 q11EdgeS003G011082F03LogP6 q11EdgeS003G011082F03LogPositive
    q11EdgeS003G011082F03LogDown_exact q11EdgeS003G011082F03LogUp_exact q11EdgeS003G011082F03LogY_exact q11EdgeS003G011082F03LogH0_exact q11EdgeS003G011082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F03LogDown = N3.frac (1188533479613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G011082F03LogUp = N3.frac (594266739807) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G011082F03LogY = N3.frac (89021851837) (2288045107389) := rfl
  have hBridge7 : q11EdgeS003G011082F03LogH0 = N3.frac (504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044) (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795) := rfl
  have hBridge8 : q11EdgeS003G011082F03LogP6 = N3.frac (247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081) (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1188533479613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1188533479612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2288045107389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2288045107388 rfl
  have hInt15 : (0 : Int) * 2288045107389 ≤ (89021851837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89021851837 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G011082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (89021851837 : Int) * (504899083032172755378191714102960646079733563520096387737308085225075529122932254827355418645986869860003911333032800255579044 : Int) * (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 : Int) = (44947051362327243733465427673854825998351836180122048801109544040128842550716053748229162093242150283324669126929731108213373387610103828 : Int) * 2288045107389 * 504644210619798452700378887846610980482945379627753233232492552153615624180373614361512161312484681074957092299013923761293795 := rfl
  have hBridge21 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0) = N3.frac (44947051362327243733465427673854825998351836180122048801109544040128842550716053748229162093242150283324669126929731108213373387610103828) (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (44947051362327243733465427673854825998351836180122048801109544040128842550716053748229162093242150283324669126929731108213373387610103828 : Int) * (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 : Int) = (89894102724654487466930855347709651996703672360244097602219088080257685101432107496458324186484300566649338253859462216426746775220207656 : Int) * 1 * 1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) = N3.frac (89894102724654487466930855347709651996703672360244097602219088080257685101432107496458324186484300566649338253859462216426746775220207656) (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47102023703465231363867704852296936759052208871357481503388356709186148577758115594478353627034299285570647868851076882217485198832732528168032099037605922636269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89021851837 : Int) * (247719098623449175645908588829485836097481640548577770539782133686748567312141150358440831324624352884971386849473309379504823716081 : Int) * (47102023703465231363867704852296936759052208871357481503388356709186148577758115594478353627034299285570647868851076882217485198832732528168032099037605922636269 : Int) = (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797 : Int) * 2288045107389 * 20586142970413573122086541499203613434646331579196466653872191856587321180615888817448375976027854170663346365777322564790724084763046089368555079921 := rfl
  have hBridge31 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) = N3.frac (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797) (47102023703465231363867704852296936759052208871357481503388356709186148577758115594478353627034299285570647868851076882217485198832732528168032099037605922636269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2288045107389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (89021851837 : Int) * (89021851837 : Int) * (5235150413446740542397321 : Int) = (7924890104488780274569 : Int) * 2288045107389 * 2288045107389 := rfl
  have hBridge36 : (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) = N3.frac (7924890104488780274569) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G011082F03LogY ^ 2) = (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogY) := pow_two q11EdgeS003G011082F03LogY
  have hBridge38 : (q11EdgeS003G011082F03LogY ^ 2) = N3.frac (7924890104488780274569) (5235150413446740542397321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5235150413446740542397321 - (7924890104488780274569 : Int) * 1) * (5235150413446740542397321 : Int) = (5227225523342251762122752 : Int) * 1 * 5235150413446740542397321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2)) = N3.frac (5227225523342251762122752) (5235150413446740542397321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47102023703465231363867704852296936759052208871357481503388356709186148577758115594478353627034299285570647868851076882217485198832732528168032099037605922636269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5235150413446740542397321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47030721385084807411331565216420359811854182286962321762066871978732154520501872279359187197463269357632317028643042865848799306578928111163600356231152903651328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5227225523342251762122752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797 : Int) * 5235150413446740542397321 * (47030721385084807411331565216420359811854182286962321762066871978732154520501872279359187197463269357632317028643042865848799306578928111163600356231152903651328 : Int) = (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797 : Int) * 47102023703465231363867704852296936759052208871357481503388356709186148577758115594478353627034299285570647868851076882217485198832732528168032099037605922636269 * (5227225523342251762122752 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))) = N3.frac (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797) (47030721385084807411331565216420359811854182286962321762066871978732154520501872279359187197463269357632317028643042865848799306578928111163600356231152903651328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47030721385084807411331565216420359811854182286962321762066871978732154520501872279359187197463269357632317028643042865848799306578928111163600356231152903651328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797 : Int) * (23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 : Int) = (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797 : Int) * 1 * 47030721385084807411331565216420359811854182286962321762066871978732154520501872279359187197463269357632317028643042865848799306578928111163600356231152903651328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2)))) = N3.frac (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797) (23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G011082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G011082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G011082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G011082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((594266739807 : Int) * 1099511627776 - (1188533479613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G011082F03LogUp - q11EdgeS003G011082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1188533479613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1188533479613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1188533479613 : Int) = (1 : Int) * 1099511627776 * (1188533479613 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G011082F03LogUp - q11EdgeS003G011082F03LogDown) / q11EdgeS003G011082F03LogDown) = N3.frac (1) (1188533479613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((89894102724654487466930855347709651996703672360244097602219088080257685101432107496458324186484300566649338253859462216426746775220207656 : Int) * 23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 - (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797 : Int) * 1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255) * (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) = (704845122240396281468192933918309563420420872708494531318599889401273327505464197257039845883130752649538491787620861204100549547040954216500214981925464731327123 : Int) * 1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 * 23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) = N3.frac (704845122240396281468192933918309563420420872708494531318599889401273327505464197257039845883130752649538491787620861204100549547040954216500214981925464731327123) (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G011082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((704845122240396281468192933918309563420420872708494531318599889401273327505464197257039845883130752649538491787620861204100549547040954216500214981925464731327123 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640) * (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 : Int) = (611907703451553567537282247296045081274178709341659572664775353830875706407787206629905294735292779350107558729907080225483255875423608375309895059476071883157336987491489683463 : Int) * 9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) + ((q11EdgeS003G011082F03LogK : Rat) * L2.lo)) = N3.frac (611907703451553567537282247296045081274178709341659572664775353830875706407787206629905294735292779350107558729907080225483255875423608375309895059476071883157336987491489683463) (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((89894102724654487466930855347709651996703672360244097602219088080257685101432107496458324186484300566649338253859462216426746775220207656 : Int) * 23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 + (22052412894851883168249863170024241357960076893743181690064268619321457529533450818439859128511817592207926304098223169068340821279766536290797 : Int) * 1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255) * (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) = (704845122240396298448550862954259602972815513627160376947859097583523228854951034134562143623887882848230020741720407204203803702672794399122647367345697675240813 : Int) * 1154648717080813884958374449483987407798807344213404019376230385096462144052411211577928165798653503296567616207864498091215719982354351255 * 23515360692542403705665782608210179905927091143481160881033435989366077260250936139679593598731634678816158514321521432924399653289464055581800178115576451825664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) = N3.frac (704845122240396298448550862954259602972815513627160376947859097583523228854951034134562143623887882848230020741720407204203803702672794399122647367345697675240813) (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1188533479613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((704845122240396298448550862954259602972815513627160376947859097583523228854951034134562143623887882848230020741720407204203803702672794399122647367345697675240813 : Int) * 1188533479613 + (1 : Int) * 9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640) * (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) = (704845122248013596591112837571796511130545914895136097228744117909497029544232248671277121513686443658535273888592091454825946510687477446349996823817026785994093 : Int) * 9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 * 1188533479613 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) + ((q11EdgeS003G011082F03LogUp - q11EdgeS003G011082F03LogDown) / q11EdgeS003G011082F03LogDown)) = N3.frac (704845122248013596591112837571796511130545914895136097228744117909497029544232248671277121513686443658535273888592091454825946510687477446349996823817026785994093) (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G011082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((704845122248013596591112837571796511130545914895136097228744117909497029544232248671277121513686443658535273888592091454825946510687477446349996823817026785994093 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640) * (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 : Int) = (611907703451698856293999680710249317778610084343708945571060713765862296540209795277628816432461868535400374887792243094125042490866179099572690530180604131876780029156995753977 : Int) * 9053413866628825426681326304160919263781930090240246939197872855905939745196610413776643535511679351344221028013785751675893866516443661398993068574496933952880640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) + ((q11EdgeS003G011082F03LogUp - q11EdgeS003G011082F03LogDown) / q11EdgeS003G011082F03LogDown)) + ((q11EdgeS003G011082F03LogK : Rat) * L2.hi)) = N3.frac (611907703451698856293999680710249317778610084343708945571060713765862296540209795277628816432461868535400374887792243094125042490866179099572690530180604131876780029156995753977) (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3896218379810 : Int) * 172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 ≤ (611907703451553567537282247296045081274178709341659572664775353830875706407787206629905294735292779350107558729907080225483255875423608375309895059476071883157336987491489683463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158764877868735530349621844734663851608028944322773038074687370888679809347646136853887455592194374478072289483111410035938786527395160182449075153503297466139972811514118668288 rfl
  have hInt114 : (611907703451553567537282247296045081274178709341659572664775353830875706407787206629905294735292779350107558729907080225483255875423608375309895059476071883157336987491489683463 : Int) * 1099511627776 < ((3896218379810 : Int)+1) * 172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13915287739266663610211802118991377269647639734848859416727135182524180543341458013373354029839304556050578635437665122674301441744771713741435950594010386660027188485881331711 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) + ((q11EdgeS003G011082F03LogK : Rat) * L2.lo))) = N3.frac (3896218379810) 1099511627776 := root129_rdn_cert (3896218379810 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3896218379812 : Int)-1) * 172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 < (611907703451698856293999680710249317778610084343708945571060713765862296540209795277628816432461868535400374887792243094125042490866179099572690530180604131876780029156995753977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145831389656669804118381516583629988519533700374999144258432114049175657826806520044266027202782668399379064743766802675436374238444733876758938379606499895097142513171695665151 rfl
  have hInt118 : (611907703451698856293999680710249317778610084343708945571060713765862296540209795277628816432461868535400374887792243094125042490866179099572690530180604131876780029156995753977 : Int) * 1099511627776 ≤ (3896218379812 : Int) * 172680165608002193959833646853655228877676584057621897491414506071203989890987594867260809622033679034122868118549075158613087969139931896190511104097307852800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26848775951332389841452130270025240358142883682622753232982392022028332064181074822994782419251010634743803374782272483176713730695198019431572724490807957702857486828304334848 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) + ((q11EdgeS003G011082F03LogUp - q11EdgeS003G011082F03LogDown) / q11EdgeS003G011082F03LogDown)) + ((q11EdgeS003G011082F03LogK : Rat) * L2.hi))) = N3.frac (3896218379812) 1099511627776 := root129_rup_cert (3896218379812 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G011082F03LogPositive.lo = N3.frac (1948109189905) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G011082F03LogPositive.hi = N3.frac (974054594953) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3896218379810 : Int) * 549755813888 = (1948109189905 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) + ((q11EdgeS003G011082F03LogK : Rat) * L2.lo))) = q11EdgeS003G011082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3896218379812 : Int) * 274877906944 = (974054594953 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G011082F03LogY * q11EdgeS003G011082F03LogP6) / ((1 : Rat) - (q11EdgeS003G011082F03LogY ^ 2))))) + ((q11EdgeS003G011082F03LogUp - q11EdgeS003G011082F03LogDown) / q11EdgeS003G011082F03LogDown)) + ((q11EdgeS003G011082F03LogK : Rat) * L2.hi))) = q11EdgeS003G011082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G011082F03LogValue : QI := ⟨((1948109189905 : Rat) / 549755813888), ((974054594953 : Rat) / 274877906944)⟩
theorem q11EdgeS003G011082F03LogValue_exact : logI q11EdgeS003G011082F03LogArgument = q11EdgeS003G011082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082F03LogArgument q11EdgeS003G011082F03LogK q11EdgeS003G011082F03LogPositive q11EdgeS003G011082F03LogValue q11EdgeS003G011082F03LogK_exact q11EdgeS003G011082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F03LogArgument = N3.frac (13512797017124705550230839768382980699321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (13512797017124705550230839768382980699321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13512797017124705550230839768382980699320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F03LogPositive.lo = N3.frac (1948109189905) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G011082F03LogPositive.hi = N3.frac (974054594953) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G011082F03LogValue.lo = N3.frac (1948109189905) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G011082F03LogValue.hi = N3.frac (974054594953) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1948109189905 : Int) * 549755813888 = (1948109189905 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G011082F03LogPositive.lo = q11EdgeS003G011082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (974054594953 : Int) * 274877906944 = (974054594953 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G011082F03LogPositive.hi = q11EdgeS003G011082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082F03AtanMagnitude : Rat := ((116141631860361939861 : Rat) / 4890640646875000000)
def q11EdgeS003G011082F03AtanReduced : Rat := ((4890640646875000000 : Rat) / 116141631860361939861)
def q11EdgeS003G011082F03AtanRatio : Rat := ((4890640646875000000 : Rat) / 116141631860361939861)
def q11EdgeS003G011082F03AtanDown : Rat := ((11574911107 : Rat) / 274877906944)
def q11EdgeS003G011082F03AtanUp : Rat := ((46299644429 : Rat) / 1099511627776)
def q11EdgeS003G011082F03AtanIndex : Nat := 0
theorem q11EdgeS003G011082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082F03AtanArgument = q11EdgeS003G011082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082F03AtanArgument = N3.frac (116141631860361939861) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (116141631860361939861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116141631860361939861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082F03AtanMagnitude = N3.frac (116141631860361939861) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (116141631860361939861 : Int) * 4890640646875000000 = (116141631860361939861 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082F03AtanArgument = q11EdgeS003G011082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082F03AtanMagnitude = q11EdgeS003G011082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G011082F03AtanMagnitude = N3.frac (116141631860361939861) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (116141631860361939861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111250991213486939860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (116141631860361939861 : Int) = (4890640646875000000 : Int) * 1 * (116141631860361939861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082F03AtanMagnitude) = N3.frac (4890640646875000000) (116141631860361939861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082F03AtanReduced = N3.frac (4890640646875000000) (116141631860361939861) := rfl
  have hInt14 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 116141631860361939861 = (4890640646875000000 : Int) * 116141631860361939861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082F03AtanMagnitude) = q11EdgeS003G011082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082F03AtanIndex_exact : atIdx q11EdgeS003G011082F03AtanReduced = q11EdgeS003G011082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G011082F03AtanReduced = N3.frac (4890640646875000000) (116141631860361939861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (116141631860361939861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116141631860361939860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4890640646875000000 : Int) * 8 < (1 : Int) * 116141631860361939861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77016506685361939860 rfl
  have hBridge13 : q11EdgeS003G011082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G011082F03AtanIndex]
theorem q11EdgeS003G011082F03AtanRatio_exact : (q11EdgeS003G011082F03AtanReduced - (q11EdgeS003G011082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082F03AtanReduced * ((q11EdgeS003G011082F03AtanIndex : Rat) / 4)) = q11EdgeS003G011082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G011082F03AtanReduced = N3.frac (4890640646875000000) (116141631860361939861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G011082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G011082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 1 - (0 : Int) * 116141631860361939861) * (116141631860361939861 : Int) = (4890640646875000000 : Int) * 116141631860361939861 * 1 := rfl
  have hBridge16 : (q11EdgeS003G011082F03AtanReduced - ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (4890640646875000000) (116141631860361939861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 116141631860361939861 * 1 := rfl
  have hBridge22 : (q11EdgeS003G011082F03AtanReduced * ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082F03AtanReduced * ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4890640646875000000 : Int) * 1 * (116141631860361939861 : Int) = (4890640646875000000 : Int) * 116141631860361939861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F03AtanReduced - ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F03AtanReduced * ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4890640646875000000) (116141631860361939861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082F03AtanRatio = N3.frac (4890640646875000000) (116141631860361939861) := rfl
  have hInt35 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (116141631860361939861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4890640646875000000 : Int) * 116141631860361939861 = (4890640646875000000 : Int) * 116141631860361939861 := rfl
  have hBridge38 : ((q11EdgeS003G011082F03AtanReduced - ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F03AtanReduced * ((q11EdgeS003G011082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082F03AtanDown_exact : rdn q11EdgeS003G011082F03AtanRatio = q11EdgeS003G011082F03AtanDown := by
  have hBridge1 : q11EdgeS003G011082F03AtanRatio = N3.frac (4890640646875000000) (116141631860361939861) := rfl
  have hInt2 : 0 < (116141631860361939861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46299644428 : Int) * 116141631860361939861 ≤ (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90566894651380255492 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 < ((46299644428 : Int)+1) * 116141631860361939861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25574737208981684368 rfl
  have hBridge5 : (rdn q11EdgeS003G011082F03AtanRatio) = N3.frac (46299644428) 1099511627776 := root129_rdn_cert (46299644428 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46299644428 : Int) * 274877906944 = (11574911107 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082F03AtanRatio) = q11EdgeS003G011082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082F03AtanUp_exact : rup q11EdgeS003G011082F03AtanRatio = q11EdgeS003G011082F03AtanUp := by
  have hBridge1 : q11EdgeS003G011082F03AtanRatio = N3.frac (4890640646875000000) (116141631860361939861) := rfl
  have hInt2 : 0 < (116141631860361939861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46299644429 : Int)-1) * 116141631860361939861 < (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90566894651380255491 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 ≤ (46299644429 : Int) * 116141631860361939861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25574737208981684369 rfl
  have hBridge5 : (rup q11EdgeS003G011082F03AtanRatio) = N3.frac (46299644429) 1099511627776 := root129_rup_cert (46299644429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F03AtanUp = N3.frac (46299644429) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46299644429 : Int) * 1099511627776 = (46299644429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082F03AtanRatio) = q11EdgeS003G011082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082F03AtanH0 : Rat := ((8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS003G011082F03AtanH1 : Rat := ((37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS003G011082F03AtanH2 : Rat := ((298553793267159506429289001858946043078100662701144191511385682828819453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G011082F03AtanH3 : Rat := ((564411735835247810363009835185523060654881005039 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G011082F03AtanH4 : Rat := ((829930693880842989921455 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G011082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F03AtanP1 : Rat := ((133978567134951965449 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G011082F03AtanP2 : Rat := ((17950256451534830907593096144548089771601 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G011082F03AtanP3 : Rat := ((2404949639081563984034850284201338752836448196343048453413849 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G011082F03AtanP4 : Rat := ((322211706675867819299720362003192008752021412648105379940719190010821636346103201 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G011082F03AtanP5 : Rat := ((43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G011082F03AtanP6 : Rat := ((5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G011082F03AtanH6_exact : hsum (-q11EdgeS003G011082F03AtanDown ^ 2) 6 0 = q11EdgeS003G011082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge8 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (-133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082F03AtanH5_exact : hsum (-q11EdgeS003G011082F03AtanDown ^ 2) 5 1 = q11EdgeS003G011082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge8 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (-133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-133978567134951965449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH6)) = q11EdgeS003G011082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F03AtanDown ^ 2) 5 0 q11EdgeS003G011082F03AtanH6 q11EdgeS003G011082F03AtanH5 q11EdgeS003G011082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ad866dde71e9345 : q11EdgeS003G011082F03AtanH4 = N3.frac (829930693880842989921455) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanH4_exact : hsum (-q11EdgeS003G011082F03AtanDown ^ 2) 4 2 = q11EdgeS003G011082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge8 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (-133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F03AtanH4 = N3.frac (829930693880842989921455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0ad866dde71e9345
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-133978567134951965449 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-133978567134951965449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH5) = N3.frac (-133978567134951965449) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-133978567134951965449 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829930693880842989921455 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH5)) = N3.frac (829930693880842989921455) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829930693880842989921455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829930693880842989921455 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH5)) = q11EdgeS003G011082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F03AtanDown ^ 2) 4 1 q11EdgeS003G011082F03AtanH5 q11EdgeS003G011082F03AtanH4 q11EdgeS003G011082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_82ac7ad0095636ac : q11EdgeS003G011082F03AtanH3 = N3.frac (564411735835247810363009835185523060654881005039) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanH3_exact : hsum (-q11EdgeS003G011082F03AtanDown ^ 2) 3 3 = q11EdgeS003G011082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge8 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (-133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F03AtanH3 = N3.frac (564411735835247810363009835185523060654881005039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_82ac7ad0095636ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F03AtanH4 = N3.frac (829930693880842989921455) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_0ad866dde71e9345
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-133978567134951965449 : Int) * (829930693880842989921455 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-111192925187471790867344102353859050383808295 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH4) = N3.frac (-111192925187471790867344102353859050383808295) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-111192925187471790867344102353859050383808295 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564411735835247810363009835185523060654881005039 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH4)) = N3.frac (564411735835247810363009835185523060654881005039) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564411735835247810363009835185523060654881005039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564411735835247810363009835185523060654881005039 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH4)) = q11EdgeS003G011082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F03AtanDown ^ 2) 3 2 q11EdgeS003G011082F03AtanH4 q11EdgeS003G011082F03AtanH3 q11EdgeS003G011082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3afe0e84d88d8f91 : q11EdgeS003G011082F03AtanH2 = N3.frac (298553793267159506429289001858946043078100662701144191511385682828819453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanH2_exact : hsum (-q11EdgeS003G011082F03AtanDown ^ 2) 2 4 = q11EdgeS003G011082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge8 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (-133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F03AtanH2 = N3.frac (298553793267159506429289001858946043078100662701144191511385682828819453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3afe0e84d88d8f91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F03AtanH3 = N3.frac (564411735835247810363009835185523060654881005039) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_82ac7ad0095636ac
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-133978567134951965449 : Int) * (564411735835247810363009835185523060654881005039 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-75619075641357522795772285185524366237598931197135231818229522897511 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH3) = N3.frac (-75619075641357522795772285185524366237598931197135231818229522897511) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-75619075641357522795772285185524366237598931197135231818229522897511 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298553793267159506429289001858946043078100662701144191511385682828819453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH3)) = N3.frac (298553793267159506429289001858946043078100662701144191511385682828819453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298553793267159506429289001858946043078100662701144191511385682828819453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298553793267159506429289001858946043078100662701144191511385682828819453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH3)) = q11EdgeS003G011082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F03AtanDown ^ 2) 2 3 q11EdgeS003G011082F03AtanH3 q11EdgeS003G011082F03AtanH2 q11EdgeS003G011082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_177606dfddfe640e : q11EdgeS003G011082F03AtanH1 = N3.frac (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanH1_exact : hsum (-q11EdgeS003G011082F03AtanDown ^ 2) 1 5 = q11EdgeS003G011082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge8 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (-133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F03AtanH1 = N3.frac (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_177606dfddfe640e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F03AtanH2 = N3.frac (298553793267159506429289001858946043078100662701144191511385682828819453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3afe0e84d88d8f91
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-133978567134951965449 : Int) * (298553793267159506429289001858946043078100662701144191511385682828819453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-39999809434638700025481025835939229722428379047480754280457831915333296373891966402715079397 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH2) = N3.frac (-39999809434638700025481025835939229722428379047480754280457831915333296373891966402715079397) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-39999809434638700025481025835939229722428379047480754280457831915333296373891966402715079397 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH2)) = N3.frac (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH2)) = q11EdgeS003G011082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F03AtanDown ^ 2) 1 4 q11EdgeS003G011082F03AtanH2 q11EdgeS003G011082F03AtanH1 q11EdgeS003G011082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fb2bd6cd79edebac : q11EdgeS003G011082F03AtanH0 = N3.frac (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanH0_exact : hsum (-q11EdgeS003G011082F03AtanDown ^ 2) 0 6 = q11EdgeS003G011082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge8 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (-133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F03AtanH0 = N3.frac (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb2bd6cd79edebac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F03AtanH1 = N3.frac (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_177606dfddfe640e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-133978567134951965449 : Int) * (37604425033226664174215395295969369186508707535899021157475417672153633123252570363866468429083 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5038186983885426920065132471716759102167927808101900247703528427838162123456434863086500853724230469552258322753267 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH1) = N3.frac (-5038186983885426920065132471716759102167927808101900247703528427838162123456434863086500853724230469552258322753267) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5038186983885426920065132471716759102167927808101900247703528427838162123456434863086500853724230469552258322753267 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH1)) = N3.frac (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F03AtanDown ^ 2)) * q11EdgeS003G011082F03AtanH1)) = q11EdgeS003G011082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F03AtanDown ^ 2) 0 5 q11EdgeS003G011082F03AtanH1 q11EdgeS003G011082F03AtanH0 q11EdgeS003G011082F03AtanH1_exact hBridge33
theorem q11EdgeS003G011082F03AtanP0_exact : (q11EdgeS003G011082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31f29b66b06e2201 : q11EdgeS003G011082F03AtanP1 = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanP1_exact : (q11EdgeS003G011082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G011082F03AtanP1 = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_31f29b66b06e2201
  have hBridge2 : q11EdgeS003G011082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge10 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (133978567134951965449 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03AtanP0 * (q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133978567134951965449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (133978567134951965449 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F03AtanP0 * (q11EdgeS003G011082F03AtanDown ^ 2)) = q11EdgeS003G011082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03AtanDown ^ 2) 0 q11EdgeS003G011082F03AtanP0 q11EdgeS003G011082F03AtanP1 q11EdgeS003G011082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f12e15c6b9961d6f : q11EdgeS003G011082F03AtanP2 = N3.frac (17950256451534830907593096144548089771601) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanP2_exact : (q11EdgeS003G011082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G011082F03AtanP2 = N3.frac (17950256451534830907593096144548089771601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f12e15c6b9961d6f
  have hBridge2 : q11EdgeS003G011082F03AtanP1 = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_31f29b66b06e2201
  have hBridge3 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge10 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (133978567134951965449 : Int) * (133978567134951965449 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (17950256451534830907593096144548089771601 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03AtanP1 * (q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (17950256451534830907593096144548089771601) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17950256451534830907593096144548089771601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (17950256451534830907593096144548089771601 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F03AtanP1 * (q11EdgeS003G011082F03AtanDown ^ 2)) = q11EdgeS003G011082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03AtanDown ^ 2) 1 q11EdgeS003G011082F03AtanP1 q11EdgeS003G011082F03AtanP2 q11EdgeS003G011082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fc25a6485e9b6ec3 : q11EdgeS003G011082F03AtanP3 = N3.frac (2404949639081563984034850284201338752836448196343048453413849) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanP3_exact : (q11EdgeS003G011082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G011082F03AtanP3 = N3.frac (2404949639081563984034850284201338752836448196343048453413849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc25a6485e9b6ec3
  have hBridge2 : q11EdgeS003G011082F03AtanP2 = N3.frac (17950256451534830907593096144548089771601) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f12e15c6b9961d6f
  have hBridge3 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge10 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17950256451534830907593096144548089771601 : Int) * (133978567134951965449 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2404949639081563984034850284201338752836448196343048453413849 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03AtanP2 * (q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (2404949639081563984034850284201338752836448196343048453413849) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2404949639081563984034850284201338752836448196343048453413849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2404949639081563984034850284201338752836448196343048453413849 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F03AtanP2 * (q11EdgeS003G011082F03AtanDown ^ 2)) = q11EdgeS003G011082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03AtanDown ^ 2) 2 q11EdgeS003G011082F03AtanP2 q11EdgeS003G011082F03AtanP3 q11EdgeS003G011082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef2ec80bdf422c7b : q11EdgeS003G011082F03AtanP4 = N3.frac (322211706675867819299720362003192008752021412648105379940719190010821636346103201) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanP4_exact : (q11EdgeS003G011082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G011082F03AtanP4 = N3.frac (322211706675867819299720362003192008752021412648105379940719190010821636346103201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ef2ec80bdf422c7b
  have hBridge2 : q11EdgeS003G011082F03AtanP3 = N3.frac (2404949639081563984034850284201338752836448196343048453413849) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_fc25a6485e9b6ec3
  have hBridge3 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge10 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2404949639081563984034850284201338752836448196343048453413849 : Int) * (133978567134951965449 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (322211706675867819299720362003192008752021412648105379940719190010821636346103201 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03AtanP3 * (q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (322211706675867819299720362003192008752021412648105379940719190010821636346103201) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322211706675867819299720362003192008752021412648105379940719190010821636346103201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (322211706675867819299720362003192008752021412648105379940719190010821636346103201 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F03AtanP3 * (q11EdgeS003G011082F03AtanDown ^ 2)) = q11EdgeS003G011082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03AtanDown ^ 2) 3 q11EdgeS003G011082F03AtanP3 q11EdgeS003G011082F03AtanP4 q11EdgeS003G011082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ffa1c0ddd935bc8e : q11EdgeS003G011082F03AtanP5 = N3.frac (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanP5_exact : (q11EdgeS003G011082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G011082F03AtanP5 = N3.frac (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ffa1c0ddd935bc8e
  have hBridge2 : q11EdgeS003G011082F03AtanP4 = N3.frac (322211706675867819299720362003192008752021412648105379940719190010821636346103201) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ef2ec80bdf422c7b
  have hBridge3 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge10 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322211706675867819299720362003192008752021412648105379940719190010821636346103201 : Int) * (133978567134951965449 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03AtanP4 * (q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F03AtanP4 * (q11EdgeS003G011082F03AtanDown ^ 2)) = q11EdgeS003G011082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03AtanDown ^ 2) 4 q11EdgeS003G011082F03AtanP4 q11EdgeS003G011082F03AtanP5 q11EdgeS003G011082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ad6c007216d70510 : q11EdgeS003G011082F03AtanP6 = N3.frac (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanP6_exact : (q11EdgeS003G011082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G011082F03AtanP6 = N3.frac (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ad6c007216d70510
  have hBridge2 : q11EdgeS003G011082F03AtanP5 = N3.frac (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ffa1c0ddd935bc8e
  have hBridge3 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11574911107 : Int) * (11574911107 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (133978567134951965449 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F03AtanDown ^ 2) = (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanDown) := pow_two q11EdgeS003G011082F03AtanDown
  have hBridge10 : (q11EdgeS003G011082F03AtanDown ^ 2) = N3.frac (133978567134951965449) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43169462774540207017776514194135752426863827612724533358043390856121551128797690308373928787140302249 : Int) * (133978567134951965449 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F03AtanP5 * (q11EdgeS003G011082F03AtanDown ^ 2)) = N3.frac (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F03AtanP5 * (q11EdgeS003G011082F03AtanDown ^ 2)) = q11EdgeS003G011082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F03AtanDown ^ 2) 5 q11EdgeS003G011082F03AtanP5 q11EdgeS003G011082F03AtanP6 q11EdgeS003G011082F03AtanP5_exact hBridge19
def q11EdgeS003G011082F03AtanSeries : QI := ⟨((96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Rat) / (45045 * 2 ^ 494)), ((96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G011082F03AtanShifted : QI := ⟨((96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Rat) / (45045 * 2 ^ 494)), ((96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS003G011082F03AtanPositive : QI := ⟨((67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313 : Rat) / (859165191650390625 * 2 ^ 494)), ((67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G011082F03AtanValue : QI := ⟨((1680836518717 : Rat) / 1099511627776), ((1680836518719 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dfaf85b43a257acf : q11EdgeS003G011082F03AtanSeries.lo = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d94d9f80850ded5 : q11EdgeS003G011082F03AtanSeries.hi = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanSeries_exact : atser q11EdgeS003G011082F03AtanRatio = q11EdgeS003G011082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082F03AtanRatio q11EdgeS003G011082F03AtanDown q11EdgeS003G011082F03AtanUp q11EdgeS003G011082F03AtanH0 q11EdgeS003G011082F03AtanP6 q11EdgeS003G011082F03AtanSeries
    q11EdgeS003G011082F03AtanDown_exact q11EdgeS003G011082F03AtanUp_exact q11EdgeS003G011082F03AtanH0_exact q11EdgeS003G011082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F03AtanDown = N3.frac (11574911107) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G011082F03AtanUp = N3.frac (46299644429) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082F03AtanH0 = N3.frac (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fb2bd6cd79edebac
  have hBridge7 : q11EdgeS003G011082F03AtanP6 = N3.frac (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ad6c007216d70510
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11574911107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11574911107 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G011082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11574911107 : Int) * (8527958779922793977489114489215634605560413107952071393779848761929125959016408238171315534969790312992633115828066573 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (98710364801766516612511459272816680713954789642742821199519342147233638809821050511255461554523472803319435461574305278153126311 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanH0) = N3.frac (98710364801766516612511459272816680713954789642742821199519342147233638809821050511255461554523472803319435461574305278153126311) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11574911107 : Int) * (5783782766518544868926682592309751385948654067613609108474644809213388227111665078503519930467786316322441727622464994801 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (66946771384650692724817317506389694101625719698921493054039534030043943323097850646434419781767447538503246146417538771040792154707 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanP6) = N3.frac (66946771384650692724817317506389694101625719698921493054039534030043943323097850646434419781767447538503246146417538771040792154707) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (66946771384650692724817317506389694101625719698921493054039534030043943323097850646434419781767447538503246146417538771040792154707 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (66946771384650692724817317506389694101625719698921493054039534030043943323097850646434419781767447538503246146417538771040792154707 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanP6) / (13 : Rat)) = N3.frac (66946771384650692724817317506389694101625719698921493054039534030043943323097850646434419781767447538503246146417538771040792154707) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((98710364801766516612511459272816680713954789642742821199519342147233638809821050511255461554523472803319435461574305278153126311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (66946771384650692724817317506389694101625719698921493054039534030043943323097850646434419781767447538503246146417538771040792154707 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanH0) - ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanP6) / (13 : Rat))) = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((98710364801766516612511459272816680713954789642742821199519342147233638809821050511255461554523472803319435461574305278153126311 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (66946771384650692724817317506389694101625719698921493054039534030043943323097850646434419781767447538503246146417538771040792154707 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (96958475796353136128405995322572321233703750557438864261643115450480661589088990257543022102193508197911975854497632069162058451611204065467880448394603 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanH0) + ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanP6) / (13 : Rat))) = N3.frac (96958475796353136128405995322572321233703750557438864261643115450480661589088990257543022102193508197911975854497632069162058451611204065467880448394603) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46299644429 : Int) * 274877906944 - (11574911107 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G011082F03AtanUp - q11EdgeS003G011082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((96958475796353136128405995322572321233703750557438864261643115450480661589088990257543022102193508197911975854497632069162058451611204065467880448394603 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanH0) + ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F03AtanUp - q11EdgeS003G011082F03AtanDown)) = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G011082F03AtanSeries.lo = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dfaf85b43a257acf
  have hBridge52 : q11EdgeS003G011082F03AtanSeries.hi = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d94d9f80850ded5
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanH0) - ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanP6) / (13 : Rat))) = q11EdgeS003G011082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanH0) + ((q11EdgeS003G011082F03AtanDown * q11EdgeS003G011082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F03AtanUp - q11EdgeS003G011082F03AtanDown)) = q11EdgeS003G011082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f9dc63e1312b2b9b : q11EdgeS003G011082F03AtanShifted.lo = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02279470220c551c : q11EdgeS003G011082F03AtanShifted.hi = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanShifted_exact : atanS q11EdgeS003G011082F03AtanReduced = q11EdgeS003G011082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082F03AtanReduced q11EdgeS003G011082F03AtanRatio q11EdgeS003G011082F03AtanIndex q11EdgeS003G011082F03AtanSeries q11EdgeS003G011082F03AtanShifted
    q11EdgeS003G011082F03AtanIndex_exact q11EdgeS003G011082F03AtanRatio_exact q11EdgeS003G011082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F03AtanSeries.lo = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dfaf85b43a257acf
  have hBridge5 : q11EdgeS003G011082F03AtanSeries.hi = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d94d9f80850ded5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G011082F03AtanSeries.lo) = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G011082F03AtanSeries.hi) = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G011082F03AtanShifted.lo = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9dc63e1312b2b9b
  have hBridge17 : q11EdgeS003G011082F03AtanShifted.hi = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02279470220c551c
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G011082F03AtanSeries.lo) = q11EdgeS003G011082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G011082F03AtanSeries.hi) = q11EdgeS003G011082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G011082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3dee70947c768a5d : q11EdgeS003G011082F03AtanPositive.lo = N3.frac (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_41d101afdce9b58b : q11EdgeS003G011082F03AtanPositive.hi = N3.frac (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G011082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F03AtanPositive_exact : atanP q11EdgeS003G011082F03AtanMagnitude = q11EdgeS003G011082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082F03AtanMagnitude q11EdgeS003G011082F03AtanReduced q11EdgeS003G011082F03AtanShifted q11EdgeS003G011082F03AtanPositive
    q11EdgeS003G011082F03AtanReduced_exact q11EdgeS003G011082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F03AtanMagnitude = N3.frac (116141631860361939861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (116141631860361939861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111250991213486939860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082F03AtanShifted.lo = N3.frac (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_f9dc63e1312b2b9b
  have hBridge24 : q11EdgeS003G011082F03AtanShifted.hi = N3.frac (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_02279470220c551c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (96958475798448524949903314515199155852987921069436289867541370940104964054502871648459374707392117854193670562381443127450331090652232297810981067883883 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F03AtanShifted.hi) = N3.frac (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (96958475796353135664464869626943020650719740238158284137376877936954714724595019429338494873125403218121446766849220627334562656937660382155190816275093 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F03AtanShifted.lo) = N3.frac (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082F03AtanPositive.lo = N3.frac (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3dee70947c768a5d
  have hBridge46 : q11EdgeS003G011082F03AtanPositive.hi = N3.frac (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41d101afdce9b58b
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F03AtanShifted.hi) = q11EdgeS003G011082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F03AtanShifted.lo) = q11EdgeS003G011082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082F03AtanValue_exact : atanI q11EdgeS003G011082F03AtanArgument = q11EdgeS003G011082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082F03AtanArgument q11EdgeS003G011082F03AtanMagnitude q11EdgeS003G011082F03AtanPositive q11EdgeS003G011082F03AtanValue
    q11EdgeS003G011082F03AtanMagnitude_exact q11EdgeS003G011082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F03AtanArgument = N3.frac (116141631860361939861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (116141631860361939861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116141631860361939861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F03AtanPositive.lo = N3.frac (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3dee70947c768a5d
  have hBridge10 : q11EdgeS003G011082F03AtanPositive.hi = N3.frac (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_41d101afdce9b58b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1680836518717 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40533696715637603924560893422193735069001180383863057086577851493564800876690456447268365494855404909973497258993221710463650937784355581768594042011384978296052645888 rfl
  have hInt13 : (67176934282035906226317845031524073658795088884495300956772320129442052198159346801216798870481782547294608755107557351572951961992853309813480058742040672729864477313 : Int) * 1099511627776 < ((1680836518717 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3409791862169855469996621332816632506763070658744325879188000145911720990539650539706380884049281290306004026120453704638053457363625921863231263588615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G011082F03AtanPositive.lo) = N3.frac (1680836518717) 1099511627776 := root129_rdn_cert (1680836518717 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1680836518719 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 40533706686770083554670397724379349577673187596438155781671260561060530072777007616079879868648252586545176739626380339179871427533029916061193694506226466087675887615 rfl
  have hInt17 : (67176934282075872605425472266135525643921490136845449034316449249857997616137358421381666523043540279725366882516229923888203083868605019630836386725333490099097822591 : Int) * 1099511627776 ≤ (1680836518719 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3409781891037375839887117030631017998091063446169227184094591078415991794453099370894866510256433613734324545487295075921832967614951587570631611093773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G011082F03AtanPositive.hi) = N3.frac (1680836518719) 1099511627776 := root129_rup_cert (1680836518719 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082F03AtanValue.lo = N3.frac (1680836518717) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082F03AtanValue.hi = N3.frac (1680836518719) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680836518717 : Int) * 1099511627776 = (1680836518717 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082F03AtanPositive.lo) = q11EdgeS003G011082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680836518719 : Int) * 1099511627776 = (1680836518719 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082F03AtanPositive.hi) = q11EdgeS003G011082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082F03 : EV := ⟨⟨((5402433441269 : Rat) / 1099511627776), ((1350608360319 : Rat) / 274877906944)⟩, ⟨((1948109189905 : Rat) / 1099511627776), ((974054594953 : Rat) / 549755813888)⟩, ⟨((1680836518717 : Rat) / 1099511627776), ((1680836518719 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082F03AtU_exact : edge q11EdgeS003G011082F03U q11EdgeS003G011082Y = q11EdgeS003G011082F03 := by
  refine q11Edge082_exact q11EdgeS003G011082F03U q11EdgeS003G011082Y q11EdgeS003G011082F03LogArgument q11EdgeS003G011082F03AtanArgument q11EdgeS003G011082F03LogValue q11EdgeS003G011082F03AtanValue q11EdgeS003G011082F03
    q11EdgeS003G011082F03LogArgument_exact q11EdgeS003G011082F03AtanArgument_exact q11EdgeS003G011082F03LogValue_exact q11EdgeS003G011082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F03U = N3.frac (116141631860361939861) (19764773452254445000) := rfl
  have hBridge5 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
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
  have hInt17 : 0 < (19764773452254445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19764773452254444999 rfl
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (116141631860361939861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116141631860361939861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082F03LogValue.lo = N3.frac (1948109189905) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G011082F03LogValue.hi = N3.frac (974054594953) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1948109189905 : Int) * (1099511627776 : Int) = (1948109189905 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.lo) = N3.frac (1948109189905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (974054594953 : Int) * (549755813888 : Int) = (974054594953 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.hi) = N3.frac (974054594953) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082F03AtanValue.lo = N3.frac (1680836518717) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082F03AtanValue.hi = N3.frac (1680836518719) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1948109189905 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (848597562129 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.lo) - (1 : Rat)) = N3.frac (848597562129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (749365456245246753064878080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (116141631860361939861 : Int) * (848597562129 : Int) * (749365456245246753064878080000 : Int) = (3398534677875411624607652038761 : Int) * 19764773452254445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.lo) - (1 : Rat))) = N3.frac (3398534677875411624607652038761) (749365456245246753064878080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1680836518717 : Int) * (543289955777803895972036608 : Int) = (205509184979730798126484375 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.lo) = N3.frac (205509184979730798126484375) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (749365456245246753064878080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21731598231112155838881464320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3398534677875411624607652038761 : Int) * 543289955777803895972036608 + (205509184979730798126484375 : Int) * 749365456245246753064878080000) * (21731598231112155838881464320000 : Int) = (106777873057576169038681284124069 : Int) * 749365456245246753064878080000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.lo)) = N3.frac (106777873057576169038681284124069) (21731598231112155838881464320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((974054594953 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (424298781065 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.hi) - (1 : Rat)) = N3.frac (424298781065) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2173159823111215583888146432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (116141631860361939861 : Int) * (424298781065 : Int) * (2173159823111215583888146432000 : Int) = (9855750565850307874548227106393 : Int) * 19764773452254445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.hi) - (1 : Rat))) = N3.frac (9855750565850307874548227106393) (2173159823111215583888146432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1680836518719 : Int) * (543289955777803895972036608 : Int) = (205509184979975330158828125 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.hi) = N3.frac (205509184979975330158828125) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2173159823111215583888146432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2173159823111215583888146432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((9855750565850307874548227106393 : Int) * 543289955777803895972036608 + (205509184979975330158828125 : Int) * 2173159823111215583888146432000) * (2173159823111215583888146432000 : Int) = (10677787305770209195183539606393 : Int) * 2173159823111215583888146432000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.hi)) = N3.frac (10677787305770209195183539606393) (2173159823111215583888146432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21731598231112155838881464320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5402433441269 : Int) * 21731598231112155838881464320000 ≤ (106777873057576169038681284124069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12110539080791017645613508460544 rfl
  have hInt80 : (106777873057576169038681284124069 : Int) * 1099511627776 < ((5402433441269 : Int)+1) * 21731598231112155838881464320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9621059150321138193267955859455 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.lo))) = N3.frac (5402433441269) 1099511627776 := root129_rdn_cert (5402433441269 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2173159823111215583888146432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5402433441276 : Int)-1) * 2173159823111215583888146432000 < (10677787305770209195183539606393 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2017465691049158395660985171967 rfl
  have hInt84 : (10677787305770209195183539606393 : Int) * 1099511627776 ≤ (5402433441276 : Int) * 2173159823111215583888146432000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155694132062057188227161260032 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.hi))) = N3.frac (5402433441276) 1099511627776 := root129_rup_cert (5402433441276 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082F03.g.lo = N3.frac (5402433441269) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5402433441269 : Int) * 1099511627776 = (5402433441269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.lo))) = q11EdgeS003G011082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082F03.g.hi = N3.frac (1350608360319) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5402433441276 : Int) * 274877906944 = (1350608360319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F03AtanValue.hi))) = q11EdgeS003G011082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082F03.l.lo = N3.frac (1948109189905) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1948109189905 : Int) * 1099511627776 = (1948109189905 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.lo) = q11EdgeS003G011082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082F03.l.hi = N3.frac (974054594953) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (974054594953 : Int) * 549755813888 = (974054594953 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F03LogValue.hi) = q11EdgeS003G011082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082F03.a.lo = N3.frac (1680836518717) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680836518717 : Int) * 1099511627776 = (1680836518717 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082F03AtanValue.lo = q11EdgeS003G011082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082F03.a.hi = N3.frac (1680836518719) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680836518719 : Int) * 1099511627776 = (1680836518719 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082F03AtanValue.hi = q11EdgeS003G011082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082F03_exact : edge (q11EdgeS003G011082X + frequencyEdge 3) q11EdgeS003G011082Y = q11EdgeS003G011082F03 := by
  rw [q11EdgeS003G011082F03U_exact]
  exact q11EdgeS003G011082F03AtU_exact

end Li2Lean.P0.Q11Data
end
