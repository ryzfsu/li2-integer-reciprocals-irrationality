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
def q11EdgeS003G011082F04U : Rat := ((135906405312616384861 : Rat) / 19764773452254445000)
def q11EdgeS003G011082F04LogArgument : Rat := ((18494469370934029037286139118560869989321 : Rat) / 390646269618942091866053022258025000000)
def q11EdgeS003G011082F04AtanArgument : Rat := ((135906405312616384861 : Rat) / 4890640646875000000)
theorem q11EdgeS003G011082F04U_exact : q11EdgeS003G011082X + frequencyEdge 4 = q11EdgeS003G011082F04U := by
  have hBridge1 : q11EdgeS003G011082X = N3.frac (46964924777471382361) (19764773452254445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46964924777471382361 : Int) * 2 + (9 : Int) * 19764773452254445000) * (19764773452254445000 : Int) = (135906405312616384861 : Int) * 19764773452254445000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G011082X + frequencyEdge 4) = N3.frac (135906405312616384861) (19764773452254445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G011082F04U = N3.frac (135906405312616384861) (19764773452254445000) := rfl
  have hInt9 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (135906405312616384861 : Int) * 19764773452254445000 = (135906405312616384861 : Int) * 19764773452254445000 := rfl
  have hBridge12 : (q11EdgeS003G011082X + frequencyEdge 4) = q11EdgeS003G011082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G011082F04LogArgument_exact : q11EdgeS003G011082F04U ^ 2 + q11EdgeS003G011082Y ^ 2 = q11EdgeS003G011082F04LogArgument := by
  have hBridge1 : q11EdgeS003G011082F04U = N3.frac (135906405312616384861) (19764773452254445000) := rfl
  have hInt2 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (135906405312616384861 : Int) * (135906405312616384861 : Int) * (390646269618942091866053022258025000000 : Int) = (18470551004997163118838873493560869989321 : Int) * 19764773452254445000 * 19764773452254445000 := rfl
  have hBridge6 : (q11EdgeS003G011082F04U * q11EdgeS003G011082F04U) = N3.frac (18470551004997163118838873493560869989321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04U ^ 2) = (q11EdgeS003G011082F04U * q11EdgeS003G011082F04U) := pow_two q11EdgeS003G011082F04U
  have hBridge8 : (q11EdgeS003G011082F04U ^ 2) = N3.frac (18470551004997163118838873493560869989321) (390646269618942091866053022258025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((18470551004997163118838873493560869989321 : Int) * 15625850784757683674642120890321 + (956734637474636737890625000000 : Int) * 390646269618942091866053022258025000000) * (390646269618942091866053022258025000000 : Int) = (18494469370934029037286139118560869989321 : Int) * 390646269618942091866053022258025000000 * 15625850784757683674642120890321 := rfl
  have hBridge21 : ((q11EdgeS003G011082F04U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = N3.frac (18494469370934029037286139118560869989321) (390646269618942091866053022258025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G011082F04LogArgument = N3.frac (18494469370934029037286139118560869989321) (390646269618942091866053022258025000000) := rfl
  have hInt23 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18494469370934029037286139118560869989321 : Int) * 390646269618942091866053022258025000000 = (18494469370934029037286139118560869989321 : Int) * 390646269618942091866053022258025000000 := rfl
  have hBridge26 : ((q11EdgeS003G011082F04U ^ 2) + (q11EdgeS003G011082Y ^ 2)) = q11EdgeS003G011082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G011082F04AtanArgument_exact : q11EdgeS003G011082F04U / q11EdgeS003G011082Y = q11EdgeS003G011082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G011082F04U = N3.frac (135906405312616384861) (19764773452254445000) := rfl
  have hBridge2 : q11EdgeS003G011082Y = N3.frac (978128129375000) (3952954690450889) := rfl
  have hInt3 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (978128129375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (135906405312616384861 : Int) * 3952954690450889 * (4890640646875000000 : Int) = (135906405312616384861 : Int) * 19764773452254445000 * (978128129375000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G011082F04U / q11EdgeS003G011082Y) = N3.frac (135906405312616384861) (4890640646875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G011082F04AtanArgument = N3.frac (135906405312616384861) (4890640646875000000) := rfl
  have hInt10 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (135906405312616384861 : Int) * 4890640646875000000 = (135906405312616384861 : Int) * 4890640646875000000 := rfl
  have hBridge13 : (q11EdgeS003G011082F04U / q11EdgeS003G011082Y) = q11EdgeS003G011082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G011082F04LogK : Int := 6
def q11EdgeS003G011082F04LogDown : Rat := ((406675538883 : Rat) / 549755813888)
def q11EdgeS003G011082F04LogUp : Rat := ((813351077767 : Rat) / 1099511627776)
def q11EdgeS003G011082F04LogY : Rat := ((-143080275005 : Rat) / 956431352771)
theorem q11EdgeS003G011082F04LogK_exact : logRed q11EdgeS003G011082F04LogArgument = q11EdgeS003G011082F04LogK := by
  have hBridge1 : q11EdgeS003G011082F04LogArgument = N3.frac (18494469370934029037286139118560869989321) (390646269618942091866053022258025000000) := rfl
  have hInt2 : (390646269618942091866053022258025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-138720726292331482670702386384224934919 : Int) * 18494469370934029037286139118560869989321 + (6567491930819772566662956791387144767898 : Int) * 390646269618942091866053022258025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G011082F04LogArgument.num = (18494469370934029037286139118560869989321 : Int) ∧ q11EdgeS003G011082F04LogArgument.den = (390646269618942091866053022258025000000 : Nat) := N3.canonical hInt2 (-138720726292331482670702386384224934919) (6567491930819772566662956791387144767898) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 18494469370934029037286139118560869989321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (18494469370934029037286139118560869989321 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 18494469370934029037286139118560869989321 = 133 := N3.log2 hInt5 hInt6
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
  have hInt21 : (18494469370934029037286139118560869989321 : Int) * 1 * (12500680627806146939713696712256800000000 : Int) = (18494469370934029037286139118560869989321 : Int) * 390646269618942091866053022258025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G011082F04LogArgument / pow2z (5 : Int)) = N3.frac (18494469370934029037286139118560869989321) (12500680627806146939713696712256800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12500680627806146939713696712256800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12500680627806146939713696712256799999999 rfl
  have hInt41 : (4 : Int) * 12500680627806146939713696712256800000000 < (18494469370934029037286139118560869989321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5480685601577499353003630506655409967962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G011082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 128 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G011082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G011082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 18494469370934029037286139118560869989321 : Int) - (Nat.log2 390646269618942091866053022258025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G011082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G011082F04LogDown_exact : rdn (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK) = q11EdgeS003G011082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogArgument = N3.frac (18494469370934029037286139118560869989321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25001361255612293879427393424513600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18494469370934029037286139118560869989321 : Int) * 1 * (25001361255612293879427393424513600000000 : Int) = (18494469370934029037286139118560869989321 : Int) * 390646269618942091866053022258025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK) = N3.frac (18494469370934029037286139118560869989321) (25001361255612293879427393424513600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25001361255612293879427393424513600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (813351077766 : Int) * 25001361255612293879427393424513600000000 ≤ (18494469370934029037286139118560869989321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19674765224737322959013892172422846980096 rfl
  have hInt18 : (18494469370934029037286139118560869989321 : Int) * 1099511627776 < ((813351077766 : Int)+1) * 25001361255612293879427393424513600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5326596030874970920413501252090753019903 rfl
  have hBridge19 : (rdn (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK)) = N3.frac (813351077766) 1099511627776 := root129_rdn_cert (813351077766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F04LogDown = N3.frac (406675538883) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813351077766 : Int) * 549755813888 = (406675538883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK)) = q11EdgeS003G011082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F04LogUp_exact : rup (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK) = q11EdgeS003G011082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G011082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G011082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G011082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogArgument = N3.frac (18494469370934029037286139118560869989321) (390646269618942091866053022258025000000) := rfl
  have hInt10 : (390646269618942091866053022258025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25001361255612293879427393424513600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18494469370934029037286139118560869989321 : Int) * 1 * (25001361255612293879427393424513600000000 : Int) = (18494469370934029037286139118560869989321 : Int) * 390646269618942091866053022258025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK) = N3.frac (18494469370934029037286139118560869989321) (25001361255612293879427393424513600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25001361255612293879427393424513600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((813351077767 : Int)-1) * 25001361255612293879427393424513600000000 < (18494469370934029037286139118560869989321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19674765224737322959013892172422846980095 rfl
  have hInt18 : (18494469370934029037286139118560869989321 : Int) * 1099511627776 ≤ (813351077767 : Int) * 25001361255612293879427393424513600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5326596030874970920413501252090753019904 rfl
  have hBridge19 : (rup (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK)) = N3.frac (813351077767) 1099511627776 := root129_rup_cert (813351077767 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G011082F04LogUp = N3.frac (813351077767) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (813351077767 : Int) * 1099511627776 = (813351077767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G011082F04LogArgument / pow2z q11EdgeS003G011082F04LogK)) = q11EdgeS003G011082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G011082F04LogY_exact : logCoordinate q11EdgeS003G011082F04LogDown = q11EdgeS003G011082F04LogY := by
  have hBridge1 : q11EdgeS003G011082F04LogDown = N3.frac (406675538883) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((406675538883 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-143080275005 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G011082F04LogDown - (1 : Rat)) = N3.frac (-143080275005) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((406675538883 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (956431352771 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G011082F04LogDown + (1 : Rat)) = N3.frac (956431352771) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-143080275005 : Int) * 549755813888 * (956431352771 : Int) = (-143080275005 : Int) * 549755813888 * (956431352771 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G011082F04LogDown - (1 : Rat)) / (q11EdgeS003G011082F04LogDown + (1 : Rat))) = N3.frac (-143080275005) (956431352771) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G011082F04LogDown = ((q11EdgeS003G011082F04LogDown - (1 : Rat)) / (q11EdgeS003G011082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G011082F04LogDown = N3.frac (-143080275005) (956431352771) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt23 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-143080275005 : Int) * 956431352771 = (-143080275005 : Int) * 956431352771 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G011082F04LogDown = q11EdgeS003G011082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G011082F04LogH0 : Rat := ((447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068 : Rat) / 443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293)
def q11EdgeS003G011082F04LogH1 : Rat := ((163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031 : Rat) / 485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173)
def q11EdgeS003G011082F04LogH2 : Rat := ((539094168983359383326104365171503937755726660614405718934074095995582533728 : Rat) / 2652320882562356307848729252615323630639574912514880096025359376896452719265)
def q11EdgeS003G011082F04LogH3 : Rat := ((84310347644959544691429658279104894635396696245919 : Rat) / 579893781674728728601093575826471705449181864203333)
def q11EdgeS003G011082F04LogH4 : Rat := ((10246617944056573392913076 : Rat) / 90561332323773139888465659)
def q11EdgeS003G011082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F04LogP1 : Rat := ((20471965095506427750025 : Rat) / 914760932563365049378441)
def q11EdgeS003G011082F04LogP2 : Rat := ((419101354871633501468558839820745383887500625 : Rat) / 836787563744197299568677598595197266160435590481)
def q11EdgeS003G011082F04LogP3 : Rat := ((8579828308411533803877038235609130342357032660871236204239531265625 : Rat) / 765460572168068198513341775646558046360627680379474775187693903866220121)
def q11EdgeS003G011082F04LogP4 : Rat := ((175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625 : Rat) / 700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361)
def q11EdgeS003G011082F04LogP5 : Rat := ((3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625 : Rat) / 640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201)
def q11EdgeS003G011082F04LogP6 : Rat := ((73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625 : Rat) / 585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641)
theorem q11EdgeS003G011082F04LogH6_exact : hsum (q11EdgeS003G011082F04LogY ^ 2) 6 0 = q11EdgeS003G011082F04LogH6 := by
  have hBridge1 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt2 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge6 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge8 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G011082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G011082F04LogH5_exact : hsum (q11EdgeS003G011082F04LogY ^ 2) 5 1 = q11EdgeS003G011082F04LogH5 := by
  have hBridge1 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt2 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge6 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge8 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20471965095506427750025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 914760932563365049378441 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH6)) = q11EdgeS003G011082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 5 0 q11EdgeS003G011082F04LogH6 q11EdgeS003G011082F04LogH5 q11EdgeS003G011082F04LogH6_exact hBridge32
theorem q11EdgeS003G011082F04LogH4_exact : hsum (q11EdgeS003G011082F04LogY ^ 2) 4 2 = q11EdgeS003G011082F04LogH4 := by
  have hBridge1 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt2 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge6 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge8 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogH4 = N3.frac (10246617944056573392913076) (90561332323773139888465659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10062370258197015543162851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20471965095506427750025 : Int) * (1 : Int) * (10062370258197015543162851 : Int) = (20471965095506427750025 : Int) * 914760932563365049378441 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH5) = N3.frac (20471965095506427750025) (10062370258197015543162851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10062370258197015543162851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90561332323773139888465659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10062370258197015543162851 + (20471965095506427750025 : Int) * 9) * (90561332323773139888465659 : Int) = (10246617944056573392913076 : Int) * 9 * 10062370258197015543162851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH5)) = N3.frac (10246617944056573392913076) (90561332323773139888465659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90561332323773139888465659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90561332323773139888465659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10246617944056573392913076 : Int) * 90561332323773139888465659 = (10246617944056573392913076 : Int) * 90561332323773139888465659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH5)) = q11EdgeS003G011082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 4 1 q11EdgeS003G011082F04LogH5 q11EdgeS003G011082F04LogH4 q11EdgeS003G011082F04LogH5_exact hBridge32
theorem q11EdgeS003G011082F04LogH3_exact : hsum (q11EdgeS003G011082F04LogY ^ 2) 3 3 = q11EdgeS003G011082F04LogH3 := by
  have hBridge1 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt2 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge6 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge8 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogH3 = N3.frac (84310347644959544691429658279104894635396696245919) (579893781674728728601093575826471705449181864203333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F04LogH4 = N3.frac (10246617944056573392913076) (90561332323773139888465659) := rfl
  have hInt19 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90561332323773139888465659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82841968810675532657299082260924529349883123457619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20471965095506427750025 : Int) * (10246617944056573392913076 : Int) * (82841968810675532657299082260924529349883123457619 : Int) = (209768404897716004875796574025766469359081826900 : Int) * 914760932563365049378441 * 90561332323773139888465659 := rfl
  have hBridge23 : ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH4) = N3.frac (209768404897716004875796574025766469359081826900) (82841968810675532657299082260924529349883123457619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82841968810675532657299082260924529349883123457619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (579893781674728728601093575826471705449181864203333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82841968810675532657299082260924529349883123457619 + (209768404897716004875796574025766469359081826900 : Int) * 7) * (579893781674728728601093575826471705449181864203333 : Int) = (84310347644959544691429658279104894635396696245919 : Int) * 7 * 82841968810675532657299082260924529349883123457619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH4)) = N3.frac (84310347644959544691429658279104894635396696245919) (579893781674728728601093575826471705449181864203333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (579893781674728728601093575826471705449181864203333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (579893781674728728601093575826471705449181864203333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84310347644959544691429658279104894635396696245919 : Int) * 579893781674728728601093575826471705449181864203333 = (84310347644959544691429658279104894635396696245919 : Int) * 579893781674728728601093575826471705449181864203333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH4)) = q11EdgeS003G011082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 3 2 q11EdgeS003G011082F04LogH4 q11EdgeS003G011082F04LogH3 q11EdgeS003G011082F04LogH4_exact hBridge32
theorem q11EdgeS003G011082F04LogH2_exact : hsum (q11EdgeS003G011082F04LogY ^ 2) 2 4 = q11EdgeS003G011082F04LogH2 := by
  have hBridge1 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt2 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge6 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge8 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogH2 = N3.frac (539094168983359383326104365171503937755726660614405718934074095995582533728) (2652320882562356307848729252615323630639574912514880096025359376896452719265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F04LogH3 = N3.frac (84310347644959544691429658279104894635396696245919) (579893781674728728601093575826471705449181864203333) := rfl
  have hInt19 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (579893781674728728601093575826471705449181864203333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (530464176512471261569745850523064726127914982502976019205071875379290543853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20471965095506427750025 : Int) * (84310347644959544691429658279104894635396696245919 : Int) * (530464176512471261569745850523064726127914982502976019205071875379290543853 : Int) = (1725998494177624351271702929687842325562335622285939945800444123258397975 : Int) * 914760932563365049378441 * 579893781674728728601093575826471705449181864203333 := rfl
  have hBridge23 : ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH3) = N3.frac (1725998494177624351271702929687842325562335622285939945800444123258397975) (530464176512471261569745850523064726127914982502976019205071875379290543853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (530464176512471261569745850523064726127914982502976019205071875379290543853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2652320882562356307848729252615323630639574912514880096025359376896452719265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 530464176512471261569745850523064726127914982502976019205071875379290543853 + (1725998494177624351271702929687842325562335622285939945800444123258397975 : Int) * 5) * (2652320882562356307848729252615323630639574912514880096025359376896452719265 : Int) = (539094168983359383326104365171503937755726660614405718934074095995582533728 : Int) * 5 * 530464176512471261569745850523064726127914982502976019205071875379290543853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH3)) = N3.frac (539094168983359383326104365171503937755726660614405718934074095995582533728) (2652320882562356307848729252615323630639574912514880096025359376896452719265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2652320882562356307848729252615323630639574912514880096025359376896452719265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2652320882562356307848729252615323630639574912514880096025359376896452719265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (539094168983359383326104365171503937755726660614405718934074095995582533728 : Int) * 2652320882562356307848729252615323630639574912514880096025359376896452719265 = (539094168983359383326104365171503937755726660614405718934074095995582533728 : Int) * 2652320882562356307848729252615323630639574912514880096025359376896452719265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH3)) = q11EdgeS003G011082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 2 3 q11EdgeS003G011082F04LogH3 q11EdgeS003G011082F04LogH2 q11EdgeS003G011082F04LogH3_exact hBridge32
theorem q11EdgeS003G011082F04LogH1_exact : hsum (q11EdgeS003G011082F04LogY ^ 2) 1 5 = q11EdgeS003G011082F04LogH1 := by
  have hBridge1 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt2 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge6 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge8 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogH1 = N3.frac (163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031) (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F04LogH2 = N3.frac (539094168983359383326104365171503937755726660614405718934074095995582533728) (2652320882562356307848729252615323630639574912514880096025359376896452719265) := rfl
  have hInt19 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2652320882562356307848729252615323630639574912514880096025359376896452719265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20471965095506427750025 : Int) * (539094168983359383326104365171503937755726660614405718934074095995582533728 : Int) * (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) = (2207263402123675435668514680056394567378484908980417086596121154341504118082590989811011943068640 : Int) * 914760932563365049378441 * 2652320882562356307848729252615323630639574912514880096025359376896452719265 := rfl
  have hBridge23 : ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH2) = N3.frac (2207263402123675435668514680056394567378484908980417086596121154341504118082590989811011943068640) (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 + (2207263402123675435668514680056394567378484908980417086596121154341504118082590989811011943068640 : Int) * 3) * (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) = (163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031 : Int) * 3 * 485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH2)) = N3.frac (163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031) (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031 : Int) * 485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 = (163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031 : Int) * 485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH2)) = q11EdgeS003G011082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 1 4 q11EdgeS003G011082F04LogH2 q11EdgeS003G011082F04LogH1 q11EdgeS003G011082F04LogH2_exact hBridge32
theorem q11EdgeS003G011082F04LogH0_exact : hsum (q11EdgeS003G011082F04LogY ^ 2) 0 6 = q11EdgeS003G011082F04LogH0 := by
  have hBridge1 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt2 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge6 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge8 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G011082F04LogH0 = N3.frac (447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068) (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G011082F04LogH1 = N3.frac (163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031) (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173) := rfl
  have hInt19 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20471965095506427750025 : Int) * (163956565001458908052734818692222794922806979940383609922555770970223729851189146792943040777493031 : Int) * (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) = (3356513075888997544047918123205978453901326415760672575653231176701701665444283372167362270801048580926680567349447575775 : Int) * 914760932563365049378441 * 485247904798005697851198912036499201066285485094209578507878949447646677199319667409396086503273173 := rfl
  have hBridge23 : ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH1) = N3.frac (3356513075888997544047918123205978453901326415760672575653231176701701665444283372167362270801048580926680567349447575775) (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 + (3356513075888997544047918123205978453901326415760672575653231176701701665444283372167362270801048580926680567349447575775 : Int) * 1) * (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) = (447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068 : Int) * 1 * 443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH1)) = N3.frac (447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068) (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068 : Int) * 443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 = (447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068 : Int) * 443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G011082F04LogY ^ 2) * q11EdgeS003G011082F04LogH1)) = q11EdgeS003G011082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 0 5 q11EdgeS003G011082F04LogH1 q11EdgeS003G011082F04LogH0 q11EdgeS003G011082F04LogH1_exact hBridge32
theorem q11EdgeS003G011082F04LogP0_exact : (q11EdgeS003G011082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F04LogP0 := by
  have hBridge1 : q11EdgeS003G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G011082F04LogP1_exact : (q11EdgeS003G011082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F04LogP1 := by
  have hBridge1 : q11EdgeS003G011082F04LogP1 = N3.frac (20471965095506427750025) (914760932563365049378441) := rfl
  have hBridge2 : q11EdgeS003G011082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt4 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge8 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge10 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20471965095506427750025 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 1 * 914760932563365049378441 := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogP0 * (q11EdgeS003G011082F04LogY ^ 2)) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20471965095506427750025 : Int) * 914760932563365049378441 = (20471965095506427750025 : Int) * 914760932563365049378441 := rfl
  have hBridge19 : (q11EdgeS003G011082F04LogP0 * (q11EdgeS003G011082F04LogY ^ 2)) = q11EdgeS003G011082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 0 q11EdgeS003G011082F04LogP0 q11EdgeS003G011082F04LogP1 q11EdgeS003G011082F04LogP0_exact hBridge19
theorem q11EdgeS003G011082F04LogP2_exact : (q11EdgeS003G011082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F04LogP2 := by
  have hBridge1 : q11EdgeS003G011082F04LogP2 = N3.frac (419101354871633501468558839820745383887500625) (836787563744197299568677598595197266160435590481) := rfl
  have hBridge2 : q11EdgeS003G011082F04LogP1 = N3.frac (20471965095506427750025) (914760932563365049378441) := rfl
  have hBridge3 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt4 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge8 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge10 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge9.trans hBridge8
  have hInt11 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (836787563744197299568677598595197266160435590481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20471965095506427750025 : Int) * (20471965095506427750025 : Int) * (836787563744197299568677598595197266160435590481 : Int) = (419101354871633501468558839820745383887500625 : Int) * 914760932563365049378441 * 914760932563365049378441 := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogP1 * (q11EdgeS003G011082F04LogY ^ 2)) = N3.frac (419101354871633501468558839820745383887500625) (836787563744197299568677598595197266160435590481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (836787563744197299568677598595197266160435590481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (836787563744197299568677598595197266160435590481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (419101354871633501468558839820745383887500625 : Int) * 836787563744197299568677598595197266160435590481 = (419101354871633501468558839820745383887500625 : Int) * 836787563744197299568677598595197266160435590481 := rfl
  have hBridge19 : (q11EdgeS003G011082F04LogP1 * (q11EdgeS003G011082F04LogY ^ 2)) = q11EdgeS003G011082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 1 q11EdgeS003G011082F04LogP1 q11EdgeS003G011082F04LogP2 q11EdgeS003G011082F04LogP1_exact hBridge19
theorem q11EdgeS003G011082F04LogP3_exact : (q11EdgeS003G011082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F04LogP3 := by
  have hBridge1 : q11EdgeS003G011082F04LogP3 = N3.frac (8579828308411533803877038235609130342357032660871236204239531265625) (765460572168068198513341775646558046360627680379474775187693903866220121) := rfl
  have hBridge2 : q11EdgeS003G011082F04LogP2 = N3.frac (419101354871633501468558839820745383887500625) (836787563744197299568677598595197266160435590481) := rfl
  have hBridge3 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt4 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge8 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge10 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge9.trans hBridge8
  have hInt11 : (836787563744197299568677598595197266160435590481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (765460572168068198513341775646558046360627680379474775187693903866220121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (419101354871633501468558839820745383887500625 : Int) * (20471965095506427750025 : Int) * (765460572168068198513341775646558046360627680379474775187693903866220121 : Int) = (8579828308411533803877038235609130342357032660871236204239531265625 : Int) * 836787563744197299568677598595197266160435590481 * 914760932563365049378441 := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogP2 * (q11EdgeS003G011082F04LogY ^ 2)) = N3.frac (8579828308411533803877038235609130342357032660871236204239531265625) (765460572168068198513341775646558046360627680379474775187693903866220121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (765460572168068198513341775646558046360627680379474775187693903866220121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (765460572168068198513341775646558046360627680379474775187693903866220121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8579828308411533803877038235609130342357032660871236204239531265625 : Int) * 765460572168068198513341775646558046360627680379474775187693903866220121 = (8579828308411533803877038235609130342357032660871236204239531265625 : Int) * 765460572168068198513341775646558046360627680379474775187693903866220121 := rfl
  have hBridge19 : (q11EdgeS003G011082F04LogP2 * (q11EdgeS003G011082F04LogY ^ 2)) = q11EdgeS003G011082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 2 q11EdgeS003G011082F04LogP2 q11EdgeS003G011082F04LogP3 q11EdgeS003G011082F04LogP2_exact hBridge19
theorem q11EdgeS003G011082F04LogP4_exact : (q11EdgeS003G011082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F04LogP4 := by
  have hBridge1 : q11EdgeS003G011082F04LogP4 = N3.frac (175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625) (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361) := rfl
  have hBridge2 : q11EdgeS003G011082F04LogP3 = N3.frac (8579828308411533803877038235609130342357032660871236204239531265625) (765460572168068198513341775646558046360627680379474775187693903866220121) := rfl
  have hBridge3 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt4 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge8 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge10 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge9.trans hBridge8
  have hInt11 : (765460572168068198513341775646558046360627680379474775187693903866220121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8579828308411533803877038235609130342357032660871236204239531265625 : Int) * (20471965095506427750025 : Int) * (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 : Int) = (175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625 : Int) * 765460572168068198513341775646558046360627680379474775187693903866220121 * 914760932563365049378441 := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogP3 * (q11EdgeS003G011082F04LogY ^ 2)) = N3.frac (175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625) (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625 : Int) * 700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 = (175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625 : Int) * 700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 := rfl
  have hBridge19 : (q11EdgeS003G011082F04LogP3 * (q11EdgeS003G011082F04LogY ^ 2)) = q11EdgeS003G011082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 3 q11EdgeS003G011082F04LogP3 q11EdgeS003G011082F04LogP4 q11EdgeS003G011082F04LogP3_exact hBridge19
theorem q11EdgeS003G011082F04LogP5_exact : (q11EdgeS003G011082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F04LogP5 := by
  have hBridge1 : q11EdgeS003G011082F04LogP5 = N3.frac (3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625) (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201) := rfl
  have hBridge2 : q11EdgeS003G011082F04LogP4 = N3.frac (175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625) (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361) := rfl
  have hBridge3 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt4 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge8 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge10 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge9.trans hBridge8
  have hInt11 : (700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175645945655238878074212957277427180527459000375757749868372434096189520544386109375390625 : Int) * (20471965095506427750025 : Int) * (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 : Int) = (3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625 : Int) * 700213426836949058948338978407646754785404740395684817471686795739749894948513228584987137811361 * 914760932563365049378441 := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogP4 * (q11EdgeS003G011082F04LogY ^ 2)) = N3.frac (3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625) (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625 : Int) * 640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 = (3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625 : Int) * 640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 := rfl
  have hBridge19 : (q11EdgeS003G011082F04LogP4 * (q11EdgeS003G011082F04LogY ^ 2)) = q11EdgeS003G011082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 4 q11EdgeS003G011082F04LogP4 q11EdgeS003G011082F04LogP5 q11EdgeS003G011082F04LogP4_exact hBridge19
theorem q11EdgeS003G011082F04LogP6_exact : (q11EdgeS003G011082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F04LogP6 := by
  have hBridge1 : q11EdgeS003G011082F04LogP6 = N3.frac (73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625) (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641) := rfl
  have hBridge2 : q11EdgeS003G011082F04LogP5 = N3.frac (3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625) (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201) := rfl
  have hBridge3 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hInt4 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge8 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge10 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge9.trans hBridge8
  have hInt11 : (640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3595817668621269196881444530357244444089113241491405093771791942097676328797523682651126097506077007324228515625 : Int) * (20471965095506427750025 : Int) * (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 : Int) = (73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625 : Int) * 640527887326757104985550694810643537190974507633513463994240708826563489153383866476692572885472802844850259942158268201 * 914760932563365049378441 := rfl
  have hBridge15 : (q11EdgeS003G011082F04LogP5 * (q11EdgeS003G011082F04LogY ^ 2)) = N3.frac (73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625) (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625 : Int) * 585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 = (73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625 : Int) * 585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 := rfl
  have hBridge19 : (q11EdgeS003G011082F04LogP5 * (q11EdgeS003G011082F04LogY ^ 2)) = q11EdgeS003G011082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04LogY ^ 2) 5 q11EdgeS003G011082F04LogP5 q11EdgeS003G011082F04LogP6 q11EdgeS003G011082F04LogP5_exact hBridge19
def q11EdgeS003G011082F04LogPositive : QI := ⟨((4241283139593 : Rat) / 1099511627776), ((132540098115 : Rat) / 34359738368)⟩
theorem q11EdgeS003G011082F04LogPositive_exact : logPos q11EdgeS003G011082F04LogArgument q11EdgeS003G011082F04LogK = q11EdgeS003G011082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G011082F04LogArgument q11EdgeS003G011082F04LogK q11EdgeS003G011082F04LogDown q11EdgeS003G011082F04LogUp q11EdgeS003G011082F04LogY q11EdgeS003G011082F04LogH0 q11EdgeS003G011082F04LogP6 q11EdgeS003G011082F04LogPositive
    q11EdgeS003G011082F04LogDown_exact q11EdgeS003G011082F04LogUp_exact q11EdgeS003G011082F04LogY_exact q11EdgeS003G011082F04LogH0_exact q11EdgeS003G011082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F04LogDown = N3.frac (406675538883) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G011082F04LogUp = N3.frac (813351077767) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082F04LogY = N3.frac (-143080275005) (956431352771) := rfl
  have hBridge7 : q11EdgeS003G011082F04LogH0 = N3.frac (447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068) (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293) := rfl
  have hBridge8 : q11EdgeS003G011082F04LogP6 = N3.frac (73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625) (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (406675538883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406675538882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G011082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (956431352771 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956431352770 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-143080275005 : Int) * 1 < (0 : Int) * 956431352771 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143080275004 rfl
  have hBridge16 : q11EdgeS003G011082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G011082F04LogY) = N3.frac (143080275005) (956431352771) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-143080275005) (956431352771))
  have hInt18 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-143080275005 : Int) * (447242338993331671299034549626981949727246660205785503123662042393510199648739302840515315280433700952407910707265127439068 : Int) * (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 : Int) = (-63991556857045330390642128951624897535145536883711579678975851548343407793014073851972908966238732627940454280932978485428220820895340 : Int) * 956431352771 * 443885825917442673754986631503775971273345333790024830548008811216808497983295019468347953009632652371481230139915679863293 := rfl
  have hBridge22 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0) = N3.frac (-63991556857045330390642128951624897535145536883711579678975851548343407793014073851972908966238732627940454280932978485428220820895340) (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-63991556857045330390642128951624897535145536883711579678975851548343407793014073851972908966238732627940454280932978485428220820895340 : Int) * (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 : Int) = (-127983113714090660781284257903249795070291073767423159357951703096686815586028147703945817932477465255880908561865956970856441641790680 : Int) * 1 * 424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) = N3.frac (-127983113714090660781284257903249795070291073767423159357951703096686815586028147703945817932477465255880908561865956970856441641790680) (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (560401714972539988815599400702487212214258489968809487547093522789509203525364511538228008545552068001113850157328691754178330265790299363483964759375960211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (143080275005 : Int) * (73613453801819921624575625681888684839955667462593332351687253291240563617799599455643342562984636960916226862262256602211914306640625 : Int) * (560401714972539988815599400702487212214258489968809487547093522789509203525364511538228008545552068001113850157328691754178330265790299363483964759375960211 : Int) = (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125 : Int) * 956431352771 * 585929887543866342766311209787340042642411535137035317466714843767137465168437437309523438102340142885873946123338582582437430485581824025254641 := rfl
  have hBridge32 : ((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) = N3.frac (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125) (560401714972539988815599400702487212214258489968809487547093522789509203525364511538228008545552068001113850157328691754178330265790299363483964759375960211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (956431352771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-143080275005 : Int) * (-143080275005 : Int) * (914760932563365049378441 : Int) = (20471965095506427750025 : Int) * 956431352771 * 956431352771 := rfl
  have hBridge37 : (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) = N3.frac (20471965095506427750025) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G011082F04LogY ^ 2) = (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogY) := pow_two q11EdgeS003G011082F04LogY
  have hBridge39 : (q11EdgeS003G011082F04LogY ^ 2) = N3.frac (20471965095506427750025) (914760932563365049378441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 914760932563365049378441 - (20471965095506427750025 : Int) * 1) * (914760932563365049378441 : Int) = (894288967467858621628416 : Int) * 1 * 914760932563365049378441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2)) = N3.frac (894288967467858621628416) (914760932563365049378441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (560401714972539988815599400702487212214258489968809487547093522789509203525364511538228008545552068001113850157328691754178330265790299363483964759375960211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (914760932563365049378441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (547860160190318149366754741625407016292592417446679122276740200548823773727174642121015973452973191173515061411456251912497154021261847770356803472967335936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (894288967467858621628416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125 : Int) * 914760932563365049378441 * (547860160190318149366754741625407016292592417446679122276740200548823773727174642121015973452973191173515061411456251912497154021261847770356803472967335936 : Int) = (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125 : Int) * 560401714972539988815599400702487212214258489968809487547093522789509203525364511538228008545552068001113850157328691754178330265790299363483964759375960211 * (894288967467858621628416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))) = N3.frac (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125) (547860160190318149366754741625407016292592417446679122276740200548823773727174642121015973452973191173515061411456251912497154021261847770356803472967335936) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (547860160190318149366754741625407016292592417446679122276740200548823773727174642121015973452973191173515061411456251912497154021261847770356803472967335936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125 : Int) * (273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 : Int) = (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125 : Int) * 1 * 547860160190318149366754741625407016292592417446679122276740200548823773727174642121015973452973191173515061411456251912497154021261847770356803472967335936 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2)))) = N3.frac (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125) (273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G011082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G011082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G011082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G011082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((813351077767 : Int) * 549755813888 - (406675538883 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G011082F04LogUp - q11EdgeS003G011082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (813351077766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (406675538883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (813351077766 : Int) = (1 : Int) * 1099511627776 * (406675538883 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G011082F04LogUp - q11EdgeS003G011082F04LogDown) / q11EdgeS003G011082F04LogDown) = N3.frac (1) (813351077766) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-127983113714090660781284257903249795070291073767423159357951703096686815586028147703945817932477465255880908561865956970856441641790680 : Int) * 273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 - (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125 : Int) * 424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903) * (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 : Int) = (-6358549257294105732393227864505021635647735812031642305201655169368085427150473728250933997819619108022131143407885388244176307091577336602821699704947235785 : Int) * 424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 * 273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) = N3.frac (-6358549257294105732393227864505021635647735812031642305201655169368085427150473728250933997819619108022131143407885388244176307091577336602821699704947235785) (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G011082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6358549257294105732393227864505021635647735812031642305201655169368085427150473728250933997819619108022131143407885388244176307091577336602821699704947235785 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536) * (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 : Int) = (38796985294724419992866566984608740456249098045703316346983083634520893637243265432220739978060826094345958346657218118092896839247742862992113830052594416243677331273026211 : Int) * 21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) + ((q11EdgeS003G011082F04LogK : Rat) * L2.lo)) = N3.frac (38796985294724419992866566984608740456249098045703316346983083634520893637243265432220739978060826094345958346657218118092896839247742862992113830052594416243677331273026211) (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7030872055775749583540019184192723375754936023899048735884832573709905096165407907219704992646489286726776621447021899543713476606193713052912311236414144512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-127983113714090660781284257903249795070291073767423159357951703096686815586028147703945817932477465255880908561865956970856441641790680 : Int) * 273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 + (10532633214032257155531826888984573674698631312556184543358775576663791200045964403092297753109263389957981176219451931076357590281634522705078125 : Int) * 424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903) * (7030872055775749583540019184192723375754936023899048735884832573709905096165407907219704992646489286726776621447021899543713476606193713052912311236414144512 : Int) = (-2119516418557360072477420087517706764914703822042684361022667583230277996114749961147951826581135084681101527118118762368793569901939422566483327736121734845 : Int) * 424546320958092308624325082176176938199490113011433985146712112572519710299411480830098813913531698501428574163754731295523488336734903 * 273930080095159074683377370812703508146296208723339561138370100274411886863587321060507986726486595586757530705728125956248577010630923885178401736483667968 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) = N3.frac (-2119516418557360072477420087517706764914703822042684361022667583230277996114749961147951826581135084681101527118118762368793569901939422566483327736121734845) (7030872055775749583540019184192723375754936023899048735884832573709905096165407907219704992646489286726776621447021899543713476606193713052912311236414144512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7030872055775749583540019184192723375754936023899048735884832573709905096165407907219704992646489286726776621447021899543713476606193713052912311236414144512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (813351077766 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2119516418557360072477420087517706764914703822042684361022667583230277996114749961147951826581135084681101527118118762368793569901939422566483327736121734845 : Int) * 813351077766 + (1 : Int) * 7030872055775749583540019184192723375754936023899048735884832573709905096165407907219704992646489286726776621447021899543713476606193713052912311236414144512) * (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 : Int) = (-6358549255646147238742096694878942659501171840032035687025201639784799097173746166692902709208831667011027128313674076470814670673220349923718586318669456439 : Int) * 7030872055775749583540019184192723375754936023899048735884832573709905096165407907219704992646489286726776621447021899543713476606193713052912311236414144512 * 813351077766 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) + ((q11EdgeS003G011082F04LogUp - q11EdgeS003G011082F04LogDown) / q11EdgeS003G011082F04LogDown)) = N3.frac (-6358549255646147238742096694878942659501171840032035687025201639784799097173746166692902709208831667011027128313674076470814670673220349923718586318669456439) (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G011082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6358549255646147238742096694878942659501171840032035687025201639784799097173746166692902709208831667011027128313674076470814670673220349923718586318669456439 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536) * (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 : Int) = (38796985295510227837876221442955127589203831091908396207164912313612094087769815032767009194761267828345715495858538822998618320382349882831824998325179935166937267416069469 : Int) * 21092616167327248750620057552578170127264808071697146207654497721129715288496223721659114977939467860180329864341065698631140429818581139158736933709242433536 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) + ((q11EdgeS003G011082F04LogUp - q11EdgeS003G011082F04LogDown) / q11EdgeS003G011082F04LogDown)) + ((q11EdgeS003G011082F04LogK : Rat) * L2.hi)) = N3.frac (38796985295510227837876221442955127589203831091908396207164912313612094087769815032767009194761267828345715495858538822998618320382349882831824998325179935166937267416069469) (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4241283139593 : Int) * 10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 ≤ (38796985294724419992866566984608740456249098045703316346983083634520893637243265432220739978060826094345958346657218118092896839247742862992113830052594416243677331273026211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7155097464573387335133657470058662915452400764922288100638124121562726597228179108490995767243724515630106385920655107427234204953746620591460550579533976116639538123636736 rfl
  have hInt115 : (38796985294724419992866566984608740456249098045703316346983083634520893637243265432220739978060826094345958346657218118092896839247742862992113830052594416243677331273026211 : Int) * 1099511627776 < ((4241283139593 : Int)+1) * 10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2902645687724228074059408913578846491240489436501903473293807241128063239891983722652915107094171764744577883193393706693602257934294465204293373651634023883360461876363263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) + ((q11EdgeS003G011082F04LogK : Rat) * L2.lo))) = N3.frac (4241283139593) 1099511627776 := root129_rdn_cert (4241283139593 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4241283139680 : Int)-1) * 10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 < (38796985295510227837876221442955127589203831091908396207164912313612094087769815032767009194761267828345715495858538822998618320382349882831824998325179935166937267416069469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6194049152694354076261654280953118096350220031038751026417770646505908206325220888337835302501630710444685822014031431036738146619366475233773054178269193119947320085970943 rfl
  have hInt119 : (38796985295510227837876221442955127589203831091908396207164912313612094087769815032767009194761267828345715495858538822998618320382349882831824998325179935166937267416069469 : Int) * 1099511627776 ≤ (4241283139680 : Int) * 10057743152297615409193066383637509406692890201424191573931931362690789837120162831143910874337896280374684269114048814120836462888041085795753924231168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3863693999603261332931412102684391310342670170385440547514160716184881630794941942806075571836265569929998447100017383084098316268674610561980870052898806880052679914029056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) + ((q11EdgeS003G011082F04LogUp - q11EdgeS003G011082F04LogDown) / q11EdgeS003G011082F04LogDown)) + ((q11EdgeS003G011082F04LogK : Rat) * L2.hi))) = N3.frac (4241283139680) 1099511627776 := root129_rup_cert (4241283139680 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G011082F04LogPositive.lo = N3.frac (4241283139593) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G011082F04LogPositive.hi = N3.frac (132540098115) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4241283139593 : Int) * 1099511627776 = (4241283139593 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) + ((q11EdgeS003G011082F04LogK : Rat) * L2.lo))) = q11EdgeS003G011082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4241283139680 : Int) * 34359738368 = (132540098115 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G011082F04LogY * q11EdgeS003G011082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G011082F04LogY) * q11EdgeS003G011082F04LogP6) / ((1 : Rat) - (q11EdgeS003G011082F04LogY ^ 2))))) + ((q11EdgeS003G011082F04LogUp - q11EdgeS003G011082F04LogDown) / q11EdgeS003G011082F04LogDown)) + ((q11EdgeS003G011082F04LogK : Rat) * L2.hi))) = q11EdgeS003G011082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G011082F04LogValue : QI := ⟨((4241283139593 : Rat) / 1099511627776), ((132540098115 : Rat) / 34359738368)⟩
theorem q11EdgeS003G011082F04LogValue_exact : logI q11EdgeS003G011082F04LogArgument = q11EdgeS003G011082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G011082F04LogArgument q11EdgeS003G011082F04LogK q11EdgeS003G011082F04LogPositive q11EdgeS003G011082F04LogValue q11EdgeS003G011082F04LogK_exact q11EdgeS003G011082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F04LogArgument = N3.frac (18494469370934029037286139118560869989321) (390646269618942091866053022258025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390646269618942091866053022258025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390646269618942091866053022258024999999 rfl
  have hInt7 : (0 : Int) * 390646269618942091866053022258025000000 < (18494469370934029037286139118560869989321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18494469370934029037286139118560869989320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G011082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F04LogPositive.lo = N3.frac (4241283139593) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G011082F04LogPositive.hi = N3.frac (132540098115) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G011082F04LogValue.lo = N3.frac (4241283139593) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G011082F04LogValue.hi = N3.frac (132540098115) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4241283139593 : Int) * 1099511627776 = (4241283139593 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G011082F04LogPositive.lo = q11EdgeS003G011082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132540098115 : Int) * 34359738368 = (132540098115 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G011082F04LogPositive.hi = q11EdgeS003G011082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G011082F04AtanMagnitude : Rat := ((135906405312616384861 : Rat) / 4890640646875000000)
def q11EdgeS003G011082F04AtanReduced : Rat := ((4890640646875000000 : Rat) / 135906405312616384861)
def q11EdgeS003G011082F04AtanRatio : Rat := ((4890640646875000000 : Rat) / 135906405312616384861)
def q11EdgeS003G011082F04AtanDown : Rat := ((4945789941 : Rat) / 137438953472)
def q11EdgeS003G011082F04AtanUp : Rat := ((39566319529 : Rat) / 1099511627776)
def q11EdgeS003G011082F04AtanIndex : Nat := 0
theorem q11EdgeS003G011082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G011082F04AtanArgument = q11EdgeS003G011082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G011082F04AtanArgument = N3.frac (135906405312616384861) (4890640646875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (0 : Int) * 4890640646875000000 ≤ (135906405312616384861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135906405312616384861 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G011082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G011082F04AtanMagnitude = N3.frac (135906405312616384861) (4890640646875000000) := rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (135906405312616384861 : Int) * 4890640646875000000 = (135906405312616384861 : Int) * 4890640646875000000 := rfl
  have hBridge11 : q11EdgeS003G011082F04AtanArgument = q11EdgeS003G011082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G011082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G011082F04AtanMagnitude = q11EdgeS003G011082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G011082F04AtanMagnitude = N3.frac (135906405312616384861) (4890640646875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt5 : (1 : Int) * 4890640646875000000 < (135906405312616384861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131015764665741384860 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4890640646875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4890640646875000000 * (135906405312616384861 : Int) = (4890640646875000000 : Int) * 1 * (135906405312616384861 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G011082F04AtanMagnitude) = N3.frac (4890640646875000000) (135906405312616384861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G011082F04AtanReduced = N3.frac (4890640646875000000) (135906405312616384861) := rfl
  have hInt14 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4890640646875000000 : Int) * 135906405312616384861 = (4890640646875000000 : Int) * 135906405312616384861 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G011082F04AtanMagnitude) = q11EdgeS003G011082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G011082F04AtanIndex_exact : atIdx q11EdgeS003G011082F04AtanReduced = q11EdgeS003G011082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G011082F04AtanReduced = N3.frac (4890640646875000000) (135906405312616384861) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (135906405312616384861 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135906405312616384860 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4890640646875000000 : Int) * 8 < (1 : Int) * 135906405312616384861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96781280137616384860 rfl
  have hBridge13 : q11EdgeS003G011082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G011082F04AtanIndex]
theorem q11EdgeS003G011082F04AtanRatio_exact : (q11EdgeS003G011082F04AtanReduced - (q11EdgeS003G011082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G011082F04AtanReduced * ((q11EdgeS003G011082F04AtanIndex : Rat) / 4)) = q11EdgeS003G011082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G011082F04AtanReduced = N3.frac (4890640646875000000) (135906405312616384861) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G011082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G011082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G011082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4890640646875000000 : Int) * 1 - (0 : Int) * 135906405312616384861) * (135906405312616384861 : Int) = (4890640646875000000 : Int) * 135906405312616384861 * 1 := rfl
  have hBridge16 : (q11EdgeS003G011082F04AtanReduced - ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (4890640646875000000) (135906405312616384861) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4890640646875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 135906405312616384861 * 1 := rfl
  have hBridge22 : (q11EdgeS003G011082F04AtanReduced * ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G011082F04AtanReduced * ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4890640646875000000 : Int) * 1 * (135906405312616384861 : Int) = (4890640646875000000 : Int) * 135906405312616384861 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F04AtanReduced - ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F04AtanReduced * ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4890640646875000000) (135906405312616384861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G011082F04AtanRatio = N3.frac (4890640646875000000) (135906405312616384861) := rfl
  have hInt35 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (135906405312616384861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4890640646875000000 : Int) * 135906405312616384861 = (4890640646875000000 : Int) * 135906405312616384861 := rfl
  have hBridge38 : ((q11EdgeS003G011082F04AtanReduced - ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G011082F04AtanReduced * ((q11EdgeS003G011082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G011082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G011082F04AtanDown_exact : rdn q11EdgeS003G011082F04AtanRatio = q11EdgeS003G011082F04AtanDown := by
  have hBridge1 : q11EdgeS003G011082F04AtanRatio = N3.frac (4890640646875000000) (135906405312616384861) := rfl
  have hInt2 : 0 < (135906405312616384861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39566319528 : Int) * 135906405312616384861 ≤ (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12144244501452134392 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 < ((39566319528 : Int)+1) * 135906405312616384861 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123762160811164250468 rfl
  have hBridge5 : (rdn q11EdgeS003G011082F04AtanRatio) = N3.frac (39566319528) 1099511627776 := root129_rdn_cert (39566319528 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39566319528 : Int) * 137438953472 = (4945789941 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G011082F04AtanRatio) = q11EdgeS003G011082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G011082F04AtanUp_exact : rup q11EdgeS003G011082F04AtanRatio = q11EdgeS003G011082F04AtanUp := by
  have hBridge1 : q11EdgeS003G011082F04AtanRatio = N3.frac (4890640646875000000) (135906405312616384861) := rfl
  have hInt2 : 0 < (135906405312616384861 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39566319529 : Int)-1) * 135906405312616384861 < (4890640646875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12144244501452134391 rfl
  have hInt4 : (4890640646875000000 : Int) * 1099511627776 ≤ (39566319529 : Int) * 135906405312616384861 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123762160811164250469 rfl
  have hBridge5 : (rup q11EdgeS003G011082F04AtanRatio) = N3.frac (39566319529) 1099511627776 := root129_rup_cert (39566319529 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G011082F04AtanUp = N3.frac (39566319529) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39566319529 : Int) * 1099511627776 = (39566319529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G011082F04AtanRatio) = q11EdgeS003G011082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G011082F04AtanH0 : Rat := ((925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453 : Rat) / (385 * 2 ^ 370))
def q11EdgeS003G011082F04AtanH1 : Rat := ((48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS003G011082F04AtanH2 : Rat := ((518499420784217744825089098487320966420530733673328851234276729354853 : Rat) / (385 * 2 ^ 222))
def q11EdgeS003G011082F04AtanH3 : Rat := ((3920982230270641300637599280723244068966252631 : Rat) / (77 * 2 ^ 148))
def q11EdgeS003G011082F04AtanH4 : Rat := ((207563977702999918351295 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G011082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G011082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G011082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G011082F04AtanP1 : Rat := ((24460838140496783481 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G011082F04AtanP2 : Rat := ((598332602535582140238980324506994477361 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G011082F04AtanP3 : Rat := ((14635716944805070076143894558399618026100409673851173273641 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G011082F04AtanP4 : Rat := ((358001903257002915394684227721115532969887136451840250268928290002553541524321 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G011082F04AtanP5 : Rat := ((8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G011082F04AtanP6 : Rat := ((214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G011082F04AtanH6_exact : hsum (-q11EdgeS003G011082F04AtanDown ^ 2) 6 0 = q11EdgeS003G011082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge8 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (-24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G011082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G011082F04AtanH5_exact : hsum (-q11EdgeS003G011082F04AtanDown ^ 2) 5 1 = q11EdgeS003G011082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge8 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (-24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-24460838140496783481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH6)) = q11EdgeS003G011082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F04AtanDown ^ 2) 5 0 q11EdgeS003G011082F04AtanH6 q11EdgeS003G011082F04AtanH5 q11EdgeS003G011082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_972118e26f2781ae : q11EdgeS003G011082F04AtanH4 = N3.frac (207563977702999918351295) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanH4_exact : hsum (-q11EdgeS003G011082F04AtanDown ^ 2) 4 2 = q11EdgeS003G011082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge8 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (-24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F04AtanH4 = N3.frac (207563977702999918351295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_972118e26f2781ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24460838140496783481 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-24460838140496783481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH5) = N3.frac (-24460838140496783481) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-24460838140496783481 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207563977702999918351295 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH5)) = N3.frac (207563977702999918351295) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207563977702999918351295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207563977702999918351295 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH5)) = q11EdgeS003G011082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F04AtanDown ^ 2) 4 1 q11EdgeS003G011082F04AtanH5 q11EdgeS003G011082F04AtanH4 q11EdgeS003G011082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a22db066fa948c4 : q11EdgeS003G011082F04AtanH3 = N3.frac (3920982230270641300637599280723244068966252631) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanH3_exact : hsum (-q11EdgeS003G011082F04AtanDown ^ 2) 3 3 = q11EdgeS003G011082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge8 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (-24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F04AtanH3 = N3.frac (3920982230270641300637599280723244068966252631) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a22db066fa948c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F04AtanH4 = N3.frac (207563977702999918351295) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_972118e26f2781ae
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-24460838140496783481 : Int) * (207563977702999918351295 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-564132095821196038955305037552508012328655 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH4) = N3.frac (-564132095821196038955305037552508012328655) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-564132095821196038955305037552508012328655 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3920982230270641300637599280723244068966252631 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH4)) = N3.frac (3920982230270641300637599280723244068966252631) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3920982230270641300637599280723244068966252631 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3920982230270641300637599280723244068966252631 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH4)) = q11EdgeS003G011082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F04AtanDown ^ 2) 3 2 q11EdgeS003G011082F04AtanH4 q11EdgeS003G011082F04AtanH3 q11EdgeS003G011082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_978017fb8513aa23 : q11EdgeS003G011082F04AtanH2 = N3.frac (518499420784217744825089098487320966420530733673328851234276729354853) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanH2_exact : hsum (-q11EdgeS003G011082F04AtanDown ^ 2) 2 4 = q11EdgeS003G011082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge8 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (-24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F04AtanH2 = N3.frac (518499420784217744825089098487320966420530733673328851234276729354853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_978017fb8513aa23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F04AtanH3 = N3.frac (3920982230270641300637599280723244068966252631) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a22db066fa948c4
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-24460838140496783481 : Int) * (3920982230270641300637599280723244068966252631 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-95910511686414244450188387561384809396859292115433805393553588511 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH3) = N3.frac (-95910511686414244450188387561384809396859292115433805393553588511) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-95910511686414244450188387561384809396859292115433805393553588511 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518499420784217744825089098487320966420530733673328851234276729354853 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH3)) = N3.frac (518499420784217744825089098487320966420530733673328851234276729354853) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518499420784217744825089098487320966420530733673328851234276729354853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518499420784217744825089098487320966420530733673328851234276729354853 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH3)) = q11EdgeS003G011082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F04AtanDown ^ 2) 2 3 q11EdgeS003G011082F04AtanH3 q11EdgeS003G011082F04AtanH2 q11EdgeS003G011082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a5f00617828fb914 : q11EdgeS003G011082F04AtanH1 = N3.frac (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanH1_exact : hsum (-q11EdgeS003G011082F04AtanDown ^ 2) 1 5 = q11EdgeS003G011082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge8 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (-24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F04AtanH1 = N3.frac (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a5f00617828fb914
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F04AtanH2 = N3.frac (518499420784217744825089098487320966420530733673328851234276729354853) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_978017fb8513aa23
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-24460838140496783481 : Int) * (518499420784217744825089098487320966420530733673328851234276729354853 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-12682930407744084069835994490313054500322660593341420032775502520291540996619618757583293 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH2) = N3.frac (-12682930407744084069835994490313054500322660593341420032775502520291540996619618757583293) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-12682930407744084069835994490313054500322660593341420032775502520291540996619618757583293 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH2)) = N3.frac (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH2)) = q11EdgeS003G011082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F04AtanDown ^ 2) 1 4 q11EdgeS003G011082F04AtanH2 q11EdgeS003G011082F04AtanH1 q11EdgeS003G011082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e6eb3ab178c631f9 : q11EdgeS003G011082F04AtanH0 = N3.frac (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanH0_exact : hsum (-q11EdgeS003G011082F04AtanDown ^ 2) 0 6 = q11EdgeS003G011082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge8 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (-24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G011082F04AtanH0 = N3.frac (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e6eb3ab178c631f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G011082F04AtanH1 = N3.frac (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a5f00617828fb914
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-24460838140496783481 : Int) * (48978129389325339198624966393879722836799990240806566770833803055028925402565430636265249481 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-399348698472198563849686686590743349385895260880043248961020681285924601081477681223419087541069300272168207787 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH1) = N3.frac (-399348698472198563849686686590743349385895260880043248961020681285924601081477681223419087541069300272168207787) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-399348698472198563849686686590743349385895260880043248961020681285924601081477681223419087541069300272168207787 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH1)) = N3.frac (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G011082F04AtanDown ^ 2)) * q11EdgeS003G011082F04AtanH1)) = q11EdgeS003G011082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G011082F04AtanDown ^ 2) 0 5 q11EdgeS003G011082F04AtanH1 q11EdgeS003G011082F04AtanH0 q11EdgeS003G011082F04AtanH1_exact hBridge33
theorem q11EdgeS003G011082F04AtanP0_exact : (q11EdgeS003G011082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G011082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G011082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9439a8069fbb6094 : q11EdgeS003G011082F04AtanP1 = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanP1_exact : (q11EdgeS003G011082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G011082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G011082F04AtanP1 = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9439a8069fbb6094
  have hBridge2 : q11EdgeS003G011082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge10 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (24460838140496783481 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04AtanP0 * (q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24460838140496783481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (24460838140496783481 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F04AtanP0 * (q11EdgeS003G011082F04AtanDown ^ 2)) = q11EdgeS003G011082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04AtanDown ^ 2) 0 q11EdgeS003G011082F04AtanP0 q11EdgeS003G011082F04AtanP1 q11EdgeS003G011082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc1d3ddbba661971 : q11EdgeS003G011082F04AtanP2 = N3.frac (598332602535582140238980324506994477361) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanP2_exact : (q11EdgeS003G011082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G011082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G011082F04AtanP2 = N3.frac (598332602535582140238980324506994477361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dc1d3ddbba661971
  have hBridge2 : q11EdgeS003G011082F04AtanP1 = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_9439a8069fbb6094
  have hBridge3 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge10 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24460838140496783481 : Int) * (24460838140496783481 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (598332602535582140238980324506994477361 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04AtanP1 * (q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (598332602535582140238980324506994477361) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598332602535582140238980324506994477361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (598332602535582140238980324506994477361 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F04AtanP1 * (q11EdgeS003G011082F04AtanDown ^ 2)) = q11EdgeS003G011082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04AtanDown ^ 2) 1 q11EdgeS003G011082F04AtanP1 q11EdgeS003G011082F04AtanP2 q11EdgeS003G011082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bb3364e860ca2e15 : q11EdgeS003G011082F04AtanP3 = N3.frac (14635716944805070076143894558399618026100409673851173273641) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanP3_exact : (q11EdgeS003G011082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G011082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G011082F04AtanP3 = N3.frac (14635716944805070076143894558399618026100409673851173273641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bb3364e860ca2e15
  have hBridge2 : q11EdgeS003G011082F04AtanP2 = N3.frac (598332602535582140238980324506994477361) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_dc1d3ddbba661971
  have hBridge3 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge10 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (598332602535582140238980324506994477361 : Int) * (24460838140496783481 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (14635716944805070076143894558399618026100409673851173273641 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04AtanP2 * (q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (14635716944805070076143894558399618026100409673851173273641) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14635716944805070076143894558399618026100409673851173273641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (14635716944805070076143894558399618026100409673851173273641 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F04AtanP2 * (q11EdgeS003G011082F04AtanDown ^ 2)) = q11EdgeS003G011082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04AtanDown ^ 2) 2 q11EdgeS003G011082F04AtanP2 q11EdgeS003G011082F04AtanP3 q11EdgeS003G011082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5e00cf99eb0efa42 : q11EdgeS003G011082F04AtanP4 = N3.frac (358001903257002915394684227721115532969887136451840250268928290002553541524321) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanP4_exact : (q11EdgeS003G011082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G011082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G011082F04AtanP4 = N3.frac (358001903257002915394684227721115532969887136451840250268928290002553541524321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5e00cf99eb0efa42
  have hBridge2 : q11EdgeS003G011082F04AtanP3 = N3.frac (14635716944805070076143894558399618026100409673851173273641) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_bb3364e860ca2e15
  have hBridge3 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge10 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14635716944805070076143894558399618026100409673851173273641 : Int) * (24460838140496783481 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (358001903257002915394684227721115532969887136451840250268928290002553541524321 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04AtanP3 * (q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (358001903257002915394684227721115532969887136451840250268928290002553541524321) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358001903257002915394684227721115532969887136451840250268928290002553541524321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (358001903257002915394684227721115532969887136451840250268928290002553541524321 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F04AtanP3 * (q11EdgeS003G011082F04AtanDown ^ 2)) = q11EdgeS003G011082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04AtanDown ^ 2) 3 q11EdgeS003G011082F04AtanP3 q11EdgeS003G011082F04AtanP4 q11EdgeS003G011082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42e2f296323130bd : q11EdgeS003G011082F04AtanP5 = N3.frac (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanP5_exact : (q11EdgeS003G011082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G011082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G011082F04AtanP5 = N3.frac (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_42e2f296323130bd
  have hBridge2 : q11EdgeS003G011082F04AtanP4 = N3.frac (358001903257002915394684227721115532969887136451840250268928290002553541524321) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_5e00cf99eb0efa42
  have hBridge3 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge10 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (358001903257002915394684227721115532969887136451840250268928290002553541524321 : Int) * (24460838140496783481 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04AtanP4 * (q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F04AtanP4 * (q11EdgeS003G011082F04AtanDown ^ 2)) = q11EdgeS003G011082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04AtanDown ^ 2) 4 q11EdgeS003G011082F04AtanP4 q11EdgeS003G011082F04AtanP5 q11EdgeS003G011082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e4796ade4712f86c : q11EdgeS003G011082F04AtanP6 = N3.frac (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanP6_exact : (q11EdgeS003G011082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G011082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G011082F04AtanP6 = N3.frac (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e4796ade4712f86c
  have hBridge2 : q11EdgeS003G011082F04AtanP5 = N3.frac (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_42e2f296323130bd
  have hBridge3 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4945789941 : Int) * (4945789941 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (24460838140496783481 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G011082F04AtanDown ^ 2) = (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanDown) := pow_two q11EdgeS003G011082F04AtanDown
  have hBridge10 : (q11EdgeS003G011082F04AtanDown ^ 2) = N3.frac (24460838140496783481) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8757026609559336566682124256634027831759335210488509066789013561403951747957030901650270232541401 : Int) * (24460838140496783481 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G011082F04AtanP5 * (q11EdgeS003G011082F04AtanDown ^ 2)) = N3.frac (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G011082F04AtanP5 * (q11EdgeS003G011082F04AtanDown ^ 2)) = q11EdgeS003G011082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G011082F04AtanDown ^ 2) 5 q11EdgeS003G011082F04AtanP5 q11EdgeS003G011082F04AtanP6 q11EdgeS003G011082F04AtanP5_exact hBridge19
def q11EdgeS003G011082F04AtanSeries : QI := ⟨((1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Rat) / (5005 * 2 ^ 481)), ((1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G011082F04AtanShifted : QI := ⟨((1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Rat) / (5005 * 2 ^ 481)), ((1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS003G011082F04AtanPositive : QI := ⟨((914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071 : Rat) / (95462799072265625 * 2 ^ 481)), ((914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297 : Rat) / (95462799072265625 * 2 ^ 481))⟩
def q11EdgeS003G011082F04AtanValue : QI := ⟨((1687559572141 : Rat) / 1099511627776), ((1687559572143 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c6623a4582694ca9 : q11EdgeS003G011082F04AtanSeries.lo = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b32f5c91edbaae9a : q11EdgeS003G011082F04AtanSeries.hi = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanSeries_exact : atser q11EdgeS003G011082F04AtanRatio = q11EdgeS003G011082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G011082F04AtanRatio q11EdgeS003G011082F04AtanDown q11EdgeS003G011082F04AtanUp q11EdgeS003G011082F04AtanH0 q11EdgeS003G011082F04AtanP6 q11EdgeS003G011082F04AtanSeries
    q11EdgeS003G011082F04AtanDown_exact q11EdgeS003G011082F04AtanUp_exact q11EdgeS003G011082F04AtanH0_exact q11EdgeS003G011082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F04AtanDown = N3.frac (4945789941) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G011082F04AtanUp = N3.frac (39566319529) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G011082F04AtanH0 = N3.frac (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_e6eb3ab178c631f9
  have hBridge7 : q11EdgeS003G011082F04AtanP6 = N3.frac (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_e4796ade4712f86c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4945789941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4945789941 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G011082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4945789941 : Int) * (925490079134283813199299143791637486323203192820735982578681371935572161460101755069905274035670144183037876730453 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (4577279523877634871560216733614593279775823425951879438854393570363032496228999133061183256148465874294488393555472415773273 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanH0) = N3.frac (4577279523877634871560216733614593279775823425951879438854393570363032496228999133061183256148465874294488393555472415773273) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4945789941 : Int) * (214204210488454254645701273368539710317605439707074535512760859500466522512737470956751647495201760600546736665396881 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (1059409029553643749265361876717014885147866898910131224276259936055921611850747028231681944216946713343674169300095776822574021 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanP6) = N3.frac (1059409029553643749265361876717014885147866898910131224276259936055921611850747028231681944216946713343674169300095776822574021) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1059409029553643749265361876717014885147866898910131224276259936055921611850747028231681944216946713343674169300095776822574021 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (1059409029553643749265361876717014885147866898910131224276259936055921611850747028231681944216946713343674169300095776822574021 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanP6) / (13 : Rat)) = N3.frac (1059409029553643749265361876717014885147866898910131224276259936055921611850747028231681944216946713343674169300095776822574021) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((4577279523877634871560216733614593279775823425951879438854393570363032496228999133061183256148465874294488393555472415773273 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (1059409029553643749265361876717014885147866898910131224276259936055921611850747028231681944216946713343674169300095776822574021 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanH0) - ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanP6) / (13 : Rat))) = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((4577279523877634871560216733614593279775823425951879438854393570363032496228999133061183256148465874294488393555472415773273 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (1059409029553643749265361876717014885147866898910131224276259936055921611850747028231681944216946713343674169300095776822574021 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1124010753126834082869992616293479302112195347733988196811665324580971167834124240294086027287090615689295837630849126598248835594347176753549042501 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanH0) + ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanP6) / (13 : Rat))) = N3.frac (1124010753126834082869992616293479302112195347733988196811665324580971167834124240294086027287090615689295837630849126598248835594347176753549042501) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((39566319529 : Int) * 137438953472 - (4945789941 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G011082F04AtanUp - q11EdgeS003G011082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1124010753126834082869992616293479302112195347733988196811665324580971167834124240294086027287090615689295837630849126598248835594347176753549042501 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanH0) + ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F04AtanUp - q11EdgeS003G011082F04AtanDown)) = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G011082F04AtanSeries.lo = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6623a4582694ca9
  have hBridge52 : q11EdgeS003G011082F04AtanSeries.hi = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b32f5c91edbaae9a
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanH0) - ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanP6) / (13 : Rat))) = q11EdgeS003G011082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanH0) + ((q11EdgeS003G011082F04AtanDown * q11EdgeS003G011082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G011082F04AtanUp - q11EdgeS003G011082F04AtanDown)) = q11EdgeS003G011082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4d6729e0ecc944f : q11EdgeS003G011082F04AtanShifted.lo = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b401c354131636fb : q11EdgeS003G011082F04AtanShifted.hi = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanShifted_exact : atanS q11EdgeS003G011082F04AtanReduced = q11EdgeS003G011082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G011082F04AtanReduced q11EdgeS003G011082F04AtanRatio q11EdgeS003G011082F04AtanIndex q11EdgeS003G011082F04AtanSeries q11EdgeS003G011082F04AtanShifted
    q11EdgeS003G011082F04AtanIndex_exact q11EdgeS003G011082F04AtanRatio_exact q11EdgeS003G011082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F04AtanSeries.lo = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c6623a4582694ca9
  have hBridge5 : q11EdgeS003G011082F04AtanSeries.hi = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b32f5c91edbaae9a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G011082F04AtanSeries.lo) = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * 1) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * 1 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G011082F04AtanSeries.hi) = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G011082F04AtanShifted.lo = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f4d6729e0ecc944f
  have hBridge17 : q11EdgeS003G011082F04AtanShifted.hi = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b401c354131636fb
  have hInt18 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G011082F04AtanSeries.lo) = q11EdgeS003G011082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G011082F04AtanSeries.hi) = q11EdgeS003G011082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G011082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7167ed51a6c9e9f9 : q11EdgeS003G011082F04AtanPositive.lo = N3.frac (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5437cf2f293cf582 : q11EdgeS003G011082F04AtanPositive.hi = N3.frac (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G011082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G011082F04AtanPositive_exact : atanP q11EdgeS003G011082F04AtanMagnitude = q11EdgeS003G011082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G011082F04AtanMagnitude q11EdgeS003G011082F04AtanReduced q11EdgeS003G011082F04AtanShifted q11EdgeS003G011082F04AtanPositive
    q11EdgeS003G011082F04AtanReduced_exact q11EdgeS003G011082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F04AtanMagnitude = N3.frac (135906405312616384861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (1 : Int) * 4890640646875000000 < (135906405312616384861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131015764665741384860 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G011082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G011082F04AtanShifted.lo = N3.frac (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f4d6729e0ecc944f
  have hBridge24 : q11EdgeS003G011082F04AtanShifted.hi = N3.frac (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b401c354131636fb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1124010753155254612675457557599724346319066150034300501579165534672446624450523456208207563273399882945720733299846129884493852942451400825042920261 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071 : Int) * 100000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F04AtanShifted.hi) = N3.frac (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) - (1124010753126834082054247663537173615177866702661886735247807812420170125141404089531026386162015403950900740583800157323619725233273428600167046331 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) = (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297 : Int) * 200000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F04AtanShifted.lo) = N3.frac (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G011082F04AtanPositive.lo = N3.frac (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7167ed51a6c9e9f9
  have hBridge46 : q11EdgeS003G011082F04AtanPositive.hi = N3.frac (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5437cf2f293cf582
  have hInt47 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G011082F04AtanShifted.hi) = q11EdgeS003G011082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) = (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G011082F04AtanShifted.lo) = q11EdgeS003G011082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G011082F04AtanValue_exact : atanI q11EdgeS003G011082F04AtanArgument = q11EdgeS003G011082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G011082F04AtanArgument q11EdgeS003G011082F04AtanMagnitude q11EdgeS003G011082F04AtanPositive q11EdgeS003G011082F04AtanValue
    q11EdgeS003G011082F04AtanMagnitude_exact q11EdgeS003G011082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F04AtanArgument = N3.frac (135906405312616384861) (4890640646875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4890640646875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4890640646874999999 rfl
  have hInt7 : (0 : Int) * 4890640646875000000 ≤ (135906405312616384861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135906405312616384861 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G011082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G011082F04AtanPositive.lo = N3.frac (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7167ed51a6c9e9f9
  have hBridge10 : q11EdgeS003G011082F04AtanPositive.hi = N3.frac (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297) (((95462799072265625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5437cf2f293cf582
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1687559572141 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) ≤ (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 219543761661616726156690593947677947448006326284782544453732999665628015365560382656960822949827348477640237351769829893024338116208984322018708599329765873156096 rfl
  have hInt13 : (914789907809093913587260425633351430371872399847523675944225984729584897768443512378668193214646999025709915657174227794806771012913560657071570541568818870109071 : Int) * 1099511627776 < ((1687559572141 : Int)+1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 376477947564287399746053475537597220409039179392943461483846368274320469161757691710643701503632479542643797005783276323090359083606302999376491400670234126843903 rfl
  have hBridge14 : (rdn q11EdgeS003G011082F04AtanPositive.lo) = N3.frac (1687559572141) 1099511627776 := root129_rdn_cert (1687559572141 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1687559572143 : Int)-1) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) < (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 219543782045692316288648445487892700674910320869310325973323136789637170960310837905377356863968256519998698782077281224177300070049058443528387045711621990121471 rfl
  have hInt17 : (914789907809635992192482239007028991985372010533321591210912902211820964689861133466818809529331175437945963653206441877856992753861367467465724996996911419997297 : Int) * 1099511627776 ≤ (1687559572143 : Int) * ((95462799072265625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 376477927180211809614095623997382467182135184808415679964256231150311313567007236462227167589491571500285335575475824991937397129766228877866812954288378009878528 rfl
  have hBridge18 : (rup q11EdgeS003G011082F04AtanPositive.hi) = N3.frac (1687559572143) 1099511627776 := root129_rup_cert (1687559572143 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G011082F04AtanValue.lo = N3.frac (1687559572141) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G011082F04AtanValue.hi = N3.frac (1687559572143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687559572141 : Int) * 1099511627776 = (1687559572141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G011082F04AtanPositive.lo) = q11EdgeS003G011082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687559572143 : Int) * 1099511627776 = (1687559572143 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G011082F04AtanPositive.hi) = q11EdgeS003G011082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G011082F04 : EV := ⟨⟨((7439060587757 : Rat) / 1099511627776), ((3719530294029 : Rat) / 549755813888)⟩, ⟨((4241283139593 : Rat) / 2199023255552), ((132540098115 : Rat) / 68719476736)⟩, ⟨((1687559572141 : Rat) / 1099511627776), ((1687559572143 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G011082F04AtU_exact : edge q11EdgeS003G011082F04U q11EdgeS003G011082Y = q11EdgeS003G011082F04 := by
  refine q11Edge082_exact q11EdgeS003G011082F04U q11EdgeS003G011082Y q11EdgeS003G011082F04LogArgument q11EdgeS003G011082F04AtanArgument q11EdgeS003G011082F04LogValue q11EdgeS003G011082F04AtanValue q11EdgeS003G011082F04
    q11EdgeS003G011082F04LogArgument_exact q11EdgeS003G011082F04AtanArgument_exact q11EdgeS003G011082F04LogValue_exact q11EdgeS003G011082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G011082F04U = N3.frac (135906405312616384861) (19764773452254445000) := rfl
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
  have hInt18 : (0 : Int) * 19764773452254445000 ≤ (135906405312616384861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135906405312616384861 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G011082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3952954690450889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3952954690450888 rfl
  have hInt22 : (0 : Int) * 3952954690450889 ≤ (978128129375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 978128129375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G011082F04LogValue.lo = N3.frac (4241283139593) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G011082F04LogValue.hi = N3.frac (132540098115) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4241283139593 : Int) * (2199023255552 : Int) = (4241283139593 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.lo) = N3.frac (4241283139593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (132540098115 : Int) * (68719476736 : Int) = (132540098115 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.hi) = N3.frac (132540098115) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G011082F04AtanValue.lo = N3.frac (1687559572141) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G011082F04AtanValue.hi = N3.frac (1687559572143) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4241283139593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2042259884041 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.lo) - (1 : Rat)) = N3.frac (2042259884041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (135906405312616384861 : Int) * (2042259884041 : Int) * (43463196462224311677762928640000 : Int) = (277556199554173084500542487903301 : Int) * 19764773452254445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.lo) - (1 : Rat))) = N3.frac (277556199554173084500542487903301) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (978128129375000 : Int) * (1687559572141 : Int) * (543289955777803895972036608 : Int) = (206331185938393961717734375 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.lo) = N3.frac (206331185938393961717734375) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43463196462224311677762928640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((277556199554173084500542487903301 : Int) * 543289955777803895972036608 + (206331185938393961717734375 : Int) * 43463196462224311677762928640000) * (43463196462224311677762928640000 : Int) = (294062694429244601437961237903301 : Int) * 43463196462224311677762928640000 * 543289955777803895972036608 := rfl
  have hBridge57 : ((q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.lo)) = N3.frac (294062694429244601437961237903301) (43463196462224311677762928640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((132540098115 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (63820621379 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.hi) - (1 : Rat)) = N3.frac (63820621379) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19764773452254445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1358224889444509739930091520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (135906405312616384861 : Int) * (63820621379 : Int) * (1358224889444509739930091520000 : Int) = (8673631236437404430085628543319 : Int) * 19764773452254445000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.hi) - (1 : Rat))) = N3.frac (8673631236437404430085628543319) (1358224889444509739930091520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3952954690450889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (978128129375000 : Int) * (1687559572143 : Int) * (543289955777803895972036608 : Int) = (206331185938638493750078125 : Int) * 3952954690450889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.hi) = N3.frac (206331185938638493750078125) (543289955777803895972036608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1358224889444509739930091520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (543289955777803895972036608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1358224889444509739930091520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8673631236437404430085628543319 : Int) * 543289955777803895972036608 + (206331185938638493750078125 : Int) * 1358224889444509739930091520000) * (1358224889444509739930091520000 : Int) = (9189459201284000664460823855819 : Int) * 1358224889444509739930091520000 * 543289955777803895972036608 := rfl
  have hBridge77 : ((q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.hi)) = N3.frac (9189459201284000664460823855819) (1358224889444509739930091520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43463196462224311677762928640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7439060587757 : Int) * 43463196462224311677762928640000 ≤ (294062694429244601437961237903301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22867907959260250266423133208576 rfl
  have hInt80 : (294062694429244601437961237903301 : Int) * 1099511627776 < ((7439060587757 : Int)+1) * 43463196462224311677762928640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20595288502964061411339795431423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.lo))) = N3.frac (7439060587757) 1099511627776 := root129_rdn_cert (7439060587757 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1358224889444509739930091520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7439060588058 : Int)-1) * 1358224889444509739930091520000 < (9189459201284000664460823855819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183961852375274252532442988543 rfl
  have hInt84 : (9189459201284000664460823855819 : Int) * 1099511627776 ≤ (7439060588058 : Int) * 1358224889444509739930091520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1174263037069235487397648531456 rfl
  have hBridge85 : (rup ((q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.hi))) = N3.frac (7439060588058) 1099511627776 := root129_rup_cert (7439060588058 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G011082F04.g.lo = N3.frac (7439060587757) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7439060587757 : Int) * 1099511627776 = (7439060587757 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.lo))) = q11EdgeS003G011082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G011082F04.g.hi = N3.frac (3719530294029) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7439060588058 : Int) * 549755813888 = (3719530294029 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G011082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G011082Y * q11EdgeS003G011082F04AtanValue.hi))) = q11EdgeS003G011082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G011082F04.l.lo = N3.frac (4241283139593) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4241283139593 : Int) * 2199023255552 = (4241283139593 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.lo) = q11EdgeS003G011082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G011082F04.l.hi = N3.frac (132540098115) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (132540098115 : Int) * 68719476736 = (132540098115 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G011082F04LogValue.hi) = q11EdgeS003G011082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G011082F04.a.lo = N3.frac (1687559572141) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687559572141 : Int) * 1099511627776 = (1687559572141 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G011082F04AtanValue.lo = q11EdgeS003G011082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G011082F04.a.hi = N3.frac (1687559572143) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687559572143 : Int) * 1099511627776 = (1687559572143 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G011082F04AtanValue.hi = q11EdgeS003G011082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G011082F04_exact : edge (q11EdgeS003G011082X + frequencyEdge 4) q11EdgeS003G011082Y = q11EdgeS003G011082F04 := by
  rw [q11EdgeS003G011082F04U_exact]
  exact q11EdgeS003G011082F04AtU_exact

end Li2Lean.P0.Q11Data
end
