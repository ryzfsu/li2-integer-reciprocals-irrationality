/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G027.Coordinates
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
def q11EdgeS001G027082P03U : Rat := ((139009257341799257151 : Rat) / 78334775100878151250)
def q11EdgeS001G027082P03LogArgument : Rat := ((19409517502227563877042641427975424636801 : Rat) / 6136336990105159571345838899617876562500)
def q11EdgeS001G027082P03AtanArgument : Rat := ((139009257341799257151 : Rat) / 9270591971875000000)
theorem q11EdgeS001G027082P03U_exact : q11EdgeS001G027082X - pinnedEdge 3 = q11EdgeS001G027082P03U := by
  have hBridge1 : q11EdgeS001G027082X = N3.frac (751873967119392406729) (313339100403512605000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313339100403512605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751873967119392406729 : Int) * 32 - (20 : Int) * 313339100403512605000) * (78334775100878151250 : Int) = (139009257341799257151 : Int) * 313339100403512605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G027082X - pinnedEdge 3) = N3.frac (139009257341799257151) (78334775100878151250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G027082P03U = N3.frac (139009257341799257151) (78334775100878151250) := rfl
  have hInt9 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139009257341799257151 : Int) * 78334775100878151250 = (139009257341799257151 : Int) * 78334775100878151250 := rfl
  have hBridge12 : (q11EdgeS001G027082X - pinnedEdge 3) = q11EdgeS001G027082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G027082P03LogArgument_exact : q11EdgeS001G027082P03U ^ 2 + q11EdgeS001G027082Y ^ 2 = q11EdgeS001G027082P03LogArgument := by
  have hBridge1 : q11EdgeS001G027082P03U = N3.frac (139009257341799257151) (78334775100878151250) := rfl
  have hInt2 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139009257341799257151 : Int) * (139009257341799257151 : Int) * (6136336990105159571345838899617876562500 : Int) = (19323573626718570676251625802975424636801 : Int) * 78334775100878151250 * 78334775100878151250 := rfl
  have hBridge6 : (q11EdgeS001G027082P03U * q11EdgeS001G027082P03U) = N3.frac (19323573626718570676251625802975424636801) (6136336990105159571345838899617876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03U ^ 2) = (q11EdgeS001G027082P03U * q11EdgeS001G027082P03U) := pow_two q11EdgeS001G027082P03U
  have hBridge8 : (q11EdgeS001G027082P03U ^ 2) = N3.frac (19323573626718570676251625802975424636801) (6136336990105159571345838899617876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt10 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7416473577500000 : Int) * (7416473577500000 : Int) * (3927255673667302125661336895755441 : Int) = (55004080325755648506250000000000 : Int) * 62667820080702521 * 62667820080702521 := rfl
  have hBridge14 : (q11EdgeS001G027082Y * q11EdgeS001G027082Y) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G027082Y ^ 2) = (q11EdgeS001G027082Y * q11EdgeS001G027082Y) := pow_two q11EdgeS001G027082Y
  have hBridge16 : (q11EdgeS001G027082Y ^ 2) = N3.frac (55004080325755648506250000000000) (3927255673667302125661336895755441) := hBridge15.trans hBridge14
  have hInt17 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3927255673667302125661336895755441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19323573626718570676251625802975424636801 : Int) * 3927255673667302125661336895755441 + (55004080325755648506250000000000 : Int) * 6136336990105159571345838899617876562500) * (6136336990105159571345838899617876562500 : Int) = (19409517502227563877042641427975424636801 : Int) * 6136336990105159571345838899617876562500 * 3927255673667302125661336895755441 := rfl
  have hBridge21 : ((q11EdgeS001G027082P03U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = N3.frac (19409517502227563877042641427975424636801) (6136336990105159571345838899617876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G027082P03LogArgument = N3.frac (19409517502227563877042641427975424636801) (6136336990105159571345838899617876562500) := rfl
  have hInt23 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19409517502227563877042641427975424636801 : Int) * 6136336990105159571345838899617876562500 = (19409517502227563877042641427975424636801 : Int) * 6136336990105159571345838899617876562500 := rfl
  have hBridge26 : ((q11EdgeS001G027082P03U ^ 2) + (q11EdgeS001G027082Y ^ 2)) = q11EdgeS001G027082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G027082P03AtanArgument_exact : q11EdgeS001G027082P03U / q11EdgeS001G027082Y = q11EdgeS001G027082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G027082P03U = N3.frac (139009257341799257151) (78334775100878151250) := rfl
  have hBridge2 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
  have hInt3 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9270591971875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (7416473577500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139009257341799257151 : Int) * 62667820080702521 * (9270591971875000000 : Int) = (139009257341799257151 : Int) * 78334775100878151250 * (7416473577500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G027082P03U / q11EdgeS001G027082Y) = N3.frac (139009257341799257151) (9270591971875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G027082P03AtanArgument = N3.frac (139009257341799257151) (9270591971875000000) := rfl
  have hInt10 : (9270591971875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9270591971875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139009257341799257151 : Int) * 9270591971875000000 = (139009257341799257151 : Int) * 9270591971875000000 := rfl
  have hBridge13 : (q11EdgeS001G027082P03U / q11EdgeS001G027082Y) = q11EdgeS001G027082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G027082P03LogK : Int := 2
def q11EdgeS001G027082P03LogDown : Rat := ((434725761835 : Rat) / 549755813888)
def q11EdgeS001G027082P03LogUp : Rat := ((869451523671 : Rat) / 1099511627776)
def q11EdgeS001G027082P03LogY : Rat := ((-115030052053 : Rat) / 984481575723)
theorem q11EdgeS001G027082P03LogK_exact : logRed q11EdgeS001G027082P03LogArgument = q11EdgeS001G027082P03LogK := by
  have hBridge1 : q11EdgeS001G027082P03LogArgument = N3.frac (19409517502227563877042641427975424636801) (6136336990105159571345838899617876562500) := rfl
  have hInt2 : (6136336990105159571345838899617876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2413492903412252884806259075005828334299 : Int) * 19409517502227563877042641427975424636801 + (7633989597673538887156607490273120647527 : Int) * 6136336990105159571345838899617876562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G027082P03LogArgument.num = (19409517502227563877042641427975424636801 : Int) ∧ q11EdgeS001G027082P03LogArgument.den = (6136336990105159571345838899617876562500 : Nat) := N3.canonical hInt2 (-2413492903412252884806259075005828334299) (7633989597673538887156607490273120647527) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19409517502227563877042641427975424636801 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19409517502227563877042641427975424636801 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19409517502227563877042641427975424636801 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6136336990105159571345838899617876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6136336990105159571345838899617876562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6136336990105159571345838899617876562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12272673980210319142691677799235753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19409517502227563877042641427975424636801 : Int) * 1 * (12272673980210319142691677799235753125000 : Int) = (19409517502227563877042641427975424636801 : Int) * 6136336990105159571345838899617876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G027082P03LogArgument / pow2z (1 : Int)) = N3.frac (19409517502227563877042641427975424636801) (12272673980210319142691677799235753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12272673980210319142691677799235753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12272673980210319142691677799235753124999 rfl
  have hInt41 : (4 : Int) * 12272673980210319142691677799235753125000 < (19409517502227563877042641427975424636801 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9137856585841415060361213086983261410402 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G027082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G027082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G027082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19409517502227563877042641427975424636801 : Int) - (Nat.log2 6136336990105159571345838899617876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G027082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G027082P03LogDown_exact : rdn (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK) = q11EdgeS001G027082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogArgument = N3.frac (19409517502227563877042641427975424636801) (6136336990105159571345838899617876562500) := rfl
  have hInt10 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19409517502227563877042641427975424636801 : Int) * 1 * (24545347960420638285383355598471506250000 : Int) = (19409517502227563877042641427975424636801 : Int) * 6136336990105159571345838899617876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK) = N3.frac (19409517502227563877042641427975424636801) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24545347960420638285383355598471506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (869451523670 : Int) * 24545347960420638285383355598471506250000 ≤ (19409517502227563877042641427975424636801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22939653081677378287476374391453165884576 rfl
  have hInt18 : (19409517502227563877042641427975424636801 : Int) * 1099511627776 < ((869451523670 : Int)+1) * 24545347960420638285383355598471506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1605694878743259997906981207018340365423 rfl
  have hBridge19 : (rdn (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK)) = N3.frac (869451523670) 1099511627776 := root129_rdn_cert (869451523670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P03LogDown = N3.frac (434725761835) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869451523670 : Int) * 549755813888 = (434725761835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK)) = q11EdgeS001G027082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P03LogUp_exact : rup (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK) = q11EdgeS001G027082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G027082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G027082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G027082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogArgument = N3.frac (19409517502227563877042641427975424636801) (6136336990105159571345838899617876562500) := rfl
  have hInt10 : (6136336990105159571345838899617876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24545347960420638285383355598471506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19409517502227563877042641427975424636801 : Int) * 1 * (24545347960420638285383355598471506250000 : Int) = (19409517502227563877042641427975424636801 : Int) * 6136336990105159571345838899617876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK) = N3.frac (19409517502227563877042641427975424636801) (24545347960420638285383355598471506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24545347960420638285383355598471506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((869451523671 : Int)-1) * 24545347960420638285383355598471506250000 < (19409517502227563877042641427975424636801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22939653081677378287476374391453165884575 rfl
  have hInt18 : (19409517502227563877042641427975424636801 : Int) * 1099511627776 ≤ (869451523671 : Int) * 24545347960420638285383355598471506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1605694878743259997906981207018340365424 rfl
  have hBridge19 : (rup (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK)) = N3.frac (869451523671) 1099511627776 := root129_rup_cert (869451523671 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G027082P03LogUp = N3.frac (869451523671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (869451523671 : Int) * 1099511627776 = (869451523671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G027082P03LogArgument / pow2z q11EdgeS001G027082P03LogK)) = q11EdgeS001G027082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G027082P03LogY_exact : logCoordinate q11EdgeS001G027082P03LogDown = q11EdgeS001G027082P03LogY := by
  have hBridge1 : q11EdgeS001G027082P03LogDown = N3.frac (434725761835) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((434725761835 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-115030052053 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G027082P03LogDown - (1 : Rat)) = N3.frac (-115030052053) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((434725761835 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (984481575723 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G027082P03LogDown + (1 : Rat)) = N3.frac (984481575723) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-115030052053 : Int) * 549755813888 * (984481575723 : Int) = (-115030052053 : Int) * 549755813888 * (984481575723 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G027082P03LogDown - (1 : Rat)) / (q11EdgeS001G027082P03LogDown + (1 : Rat))) = N3.frac (-115030052053) (984481575723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G027082P03LogDown = ((q11EdgeS001G027082P03LogDown - (1 : Rat)) / (q11EdgeS001G027082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G027082P03LogDown = N3.frac (-115030052053) (984481575723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt23 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-115030052053 : Int) * 984481575723 = (-115030052053 : Int) * 984481575723 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G027082P03LogDown = q11EdgeS001G027082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G027082P03LogH0 : Rat := ((47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844 : Rat) / 47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695)
def q11EdgeS001G027082P03LogH1 : Rat := ((16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261 : Rat) / 48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455)
def q11EdgeS001G027082P03LogH2 : Rat := ((10113415674278604334710135469666046002091569057259859508211990178568348064 : Rat) / 50073534382065211277279337773977790112543810070915285264609558502485706895)
def q11EdgeS001G027082P03LogH3 : Rat := ((10443865396785104163033126833234541755308016434951 : Rat) / 72330438269233981611530718631562713643358743472957)
def q11EdgeS001G027082P03LogH4 : Rat := ((1197814546466254868703700 : Rat) / 10661243702318450812700019)
def q11EdgeS001G027082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P03LogP1 : Rat := ((13231912875315889514809 : Rat) / 969203972938040982972729)
def q11EdgeS001G027082P03LogP2 : Rat := ((175083518339950410701257206717316265430306481 : Rat) / 939356341158882878071827514695619657705957707441)
def q11EdgeS001G027082P03LogP3 : Rat := ((2316689860577995513878962600606933998470437391845226248887258177129 : Rat) / 910427897855731114132351595890505274773523819471187004811082881863376489)
def q11EdgeS001G027082P03LogP4 : Rat := ((30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361 : Rat) / 882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481)
def q11EdgeS001G027082P03LogP5 : Rat := ((405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049 : Rat) / 855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649)
def q11EdgeS001G027082P03LogP6 : Rat := ((5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641 : Rat) / 828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121)
theorem q11EdgeS001G027082P03LogH6_exact : hsum (q11EdgeS001G027082P03LogY ^ 2) 6 0 = q11EdgeS001G027082P03LogH6 := by
  have hBridge1 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt2 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge6 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge8 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G027082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G027082P03LogH5_exact : hsum (q11EdgeS001G027082P03LogY ^ 2) 5 1 = q11EdgeS001G027082P03LogH5 := by
  have hBridge1 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt2 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge6 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge8 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13231912875315889514809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 969203972938040982972729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH6)) = q11EdgeS001G027082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 5 0 q11EdgeS001G027082P03LogH6 q11EdgeS001G027082P03LogH5 q11EdgeS001G027082P03LogH6_exact hBridge32
theorem q11EdgeS001G027082P03LogH4_exact : hsum (q11EdgeS001G027082P03LogY ^ 2) 4 2 = q11EdgeS001G027082P03LogH4 := by
  have hBridge1 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt2 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge6 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge8 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogH4 = N3.frac (1197814546466254868703700) (10661243702318450812700019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10661243702318450812700019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13231912875315889514809 : Int) * (1 : Int) * (10661243702318450812700019 : Int) = (13231912875315889514809 : Int) * 969203972938040982972729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH5) = N3.frac (13231912875315889514809) (10661243702318450812700019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10661243702318450812700019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10661243702318450812700019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10661243702318450812700019 + (13231912875315889514809 : Int) * 9) * (10661243702318450812700019 : Int) = (1197814546466254868703700 : Int) * 9 * 10661243702318450812700019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH5)) = N3.frac (1197814546466254868703700) (10661243702318450812700019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10661243702318450812700019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10661243702318450812700019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1197814546466254868703700 : Int) * 10661243702318450812700019 = (1197814546466254868703700 : Int) * 10661243702318450812700019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH5)) = q11EdgeS001G027082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 4 1 q11EdgeS001G027082P03LogH5 q11EdgeS001G027082P03LogH4 q11EdgeS001G027082P03LogH5_exact hBridge32
theorem q11EdgeS001G027082P03LogH3_exact : hsum (q11EdgeS001G027082P03LogY ^ 2) 3 3 = q11EdgeS001G027082P03LogH3 := by
  have hBridge1 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt2 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge6 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge8 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogH3 = N3.frac (10443865396785104163033126833234541755308016434951) (72330438269233981611530718631562713643358743472957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P03LogH4 = N3.frac (1197814546466254868703700) (10661243702318450812700019) := rfl
  have hInt19 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10661243702318450812700019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10332919752747711658790102661651816234765534781851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13231912875315889514809 : Int) * (1197814546466254868703700 : Int) * (10332919752747711658790102661651816234765534781851 : Int) = (15849377719627500606146310226103645791783093300 : Int) * 969203972938040982972729 * 10661243702318450812700019 := rfl
  have hBridge23 : ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH4) = N3.frac (15849377719627500606146310226103645791783093300) (10332919752747711658790102661651816234765534781851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10332919752747711658790102661651816234765534781851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (72330438269233981611530718631562713643358743472957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10332919752747711658790102661651816234765534781851 + (15849377719627500606146310226103645791783093300 : Int) * 7) * (72330438269233981611530718631562713643358743472957 : Int) = (10443865396785104163033126833234541755308016434951 : Int) * 7 * 10332919752747711658790102661651816234765534781851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH4)) = N3.frac (10443865396785104163033126833234541755308016434951) (72330438269233981611530718631562713643358743472957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (72330438269233981611530718631562713643358743472957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (72330438269233981611530718631562713643358743472957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10443865396785104163033126833234541755308016434951 : Int) * 72330438269233981611530718631562713643358743472957 = (10443865396785104163033126833234541755308016434951 : Int) * 72330438269233981611530718631562713643358743472957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH4)) = q11EdgeS001G027082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 3 2 q11EdgeS001G027082P03LogH4 q11EdgeS001G027082P03LogH3 q11EdgeS001G027082P03LogH4_exact hBridge32
theorem q11EdgeS001G027082P03LogH2_exact : hsum (q11EdgeS001G027082P03LogY ^ 2) 2 4 = q11EdgeS001G027082P03LogH2 := by
  have hBridge1 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt2 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge6 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge8 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogH2 = N3.frac (10113415674278604334710135469666046002091569057259859508211990178568348064) (50073534382065211277279337773977790112543810070915285264609558502485706895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P03LogH3 = N3.frac (10443865396785104163033126833234541755308016434951) (72330438269233981611530718631562713643358743472957) := rfl
  have hInt19 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (72330438269233981611530718631562713643358743472957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10014706876413042255455867554795558022508762014183057052921911700497141379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13231912875315889514809 : Int) * (10443865396785104163033126833234541755308016434951 : Int) * (10014706876413042255455867554795558022508762014183057052921911700497141379 : Int) = (19741759573112415850853582974097595916561408615360491058015695614241337 : Int) * 969203972938040982972729 * 72330438269233981611530718631562713643358743472957 := rfl
  have hBridge23 : ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH3) = N3.frac (19741759573112415850853582974097595916561408615360491058015695614241337) (10014706876413042255455867554795558022508762014183057052921911700497141379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10014706876413042255455867554795558022508762014183057052921911700497141379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50073534382065211277279337773977790112543810070915285264609558502485706895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10014706876413042255455867554795558022508762014183057052921911700497141379 + (19741759573112415850853582974097595916561408615360491058015695614241337 : Int) * 5) * (50073534382065211277279337773977790112543810070915285264609558502485706895 : Int) = (10113415674278604334710135469666046002091569057259859508211990178568348064 : Int) * 5 * 10014706876413042255455867554795558022508762014183057052921911700497141379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH3)) = N3.frac (10113415674278604334710135469666046002091569057259859508211990178568348064) (50073534382065211277279337773977790112543810070915285264609558502485706895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50073534382065211277279337773977790112543810070915285264609558502485706895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50073534382065211277279337773977790112543810070915285264609558502485706895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10113415674278604334710135469666046002091569057259859508211990178568348064 : Int) * 50073534382065211277279337773977790112543810070915285264609558502485706895 = (10113415674278604334710135469666046002091569057259859508211990178568348064 : Int) * 50073534382065211277279337773977790112543810070915285264609558502485706895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH3)) = q11EdgeS001G027082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 2 3 q11EdgeS001G027082P03LogH3 q11EdgeS001G027082P03LogH2 q11EdgeS001G027082P03LogH3_exact hBridge32
theorem q11EdgeS001G027082P03LogH1_exact : hsum (q11EdgeS001G027082P03LogY ^ 2) 1 5 = q11EdgeS001G027082P03LogH1 := by
  have hBridge1 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt2 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge6 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge8 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogH1 = N3.frac (16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261) (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P03LogH2 = N3.frac (10113415674278604334710135469666046002091569057259859508211990178568348064) (50073534382065211277279337773977790112543810070915285264609558502485706895) := rfl
  have hInt19 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50073534382065211277279337773977790112543810070915285264609558502485706895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13231912875315889514809 : Int) * (10113415674278604334710135469666046002091569057259859508211990178568348064 : Int) * (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) = (133819835073908593003891454818449594976585178146570527196088735632252664744147152740181594479776 : Int) * 969203972938040982972729 * 50073534382065211277279337773977790112543810070915285264609558502485706895 := rfl
  have hBridge23 : ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH2) = N3.frac (133819835073908593003891454818449594976585178146570527196088735632252664744147152740181594479776) (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 + (133819835073908593003891454818449594976585178146570527196088735632252664744147152740181594479776 : Int) * 3) * (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) = (16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261 : Int) * 3 * 48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH2)) = N3.frac (16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261) (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261 : Int) * 48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 = (16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261 : Int) * 48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH2)) = q11EdgeS001G027082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 1 4 q11EdgeS001G027082P03LogH2 q11EdgeS001G027082P03LogH1 q11EdgeS001G027082P03LogH2_exact hBridge32
theorem q11EdgeS001G027082P03LogH0_exact : hsum (q11EdgeS001G027082P03LogY ^ 2) 0 6 = q11EdgeS001G027082P03LogH0 := by
  have hBridge1 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt2 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge6 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge8 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G027082P03LogH0 = N3.frac (47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844) (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G027082P03LogH1 = N3.frac (16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261) (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455) := rfl
  have hInt19 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13231912875315889514809 : Int) * (16310975989122973841547064963010918798712672172029511883629470997189370538170253855844978285235261 : Int) * (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) = (215825413199444603823520123870767076415369263009826156319184577706897934100396148599168282881659104049127482405708480149 : Int) * 969203972938040982972729 * 48531468462147195745629520524577407611208260981648824069300146784671353620278320109314390072266455 := rfl
  have hBridge23 : ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH1) = N3.frac (215825413199444603823520123870767076415369263009826156319184577706897934100396148599168282881659104049127482405708480149) (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 + (215825413199444603823520123870767076415369263009826156319184577706897934100396148599168282881659104049127482405708480149 : Int) * 1) * (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) = (47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844 : Int) * 1 * 47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH1)) = N3.frac (47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844) (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844 : Int) * 47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 = (47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844 : Int) * 47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G027082P03LogY ^ 2) * q11EdgeS001G027082P03LogH1)) = q11EdgeS001G027082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 0 5 q11EdgeS001G027082P03LogH1 q11EdgeS001G027082P03LogH0 q11EdgeS001G027082P03LogH1_exact hBridge32
theorem q11EdgeS001G027082P03LogP0_exact : (q11EdgeS001G027082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P03LogP0 := by
  have hBridge1 : q11EdgeS001G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G027082P03LogP1_exact : (q11EdgeS001G027082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P03LogP1 := by
  have hBridge1 : q11EdgeS001G027082P03LogP1 = N3.frac (13231912875315889514809) (969203972938040982972729) := rfl
  have hBridge2 : q11EdgeS001G027082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt4 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge8 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge10 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13231912875315889514809 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 1 * 969203972938040982972729 := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogP0 * (q11EdgeS001G027082P03LogY ^ 2)) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13231912875315889514809 : Int) * 969203972938040982972729 = (13231912875315889514809 : Int) * 969203972938040982972729 := rfl
  have hBridge19 : (q11EdgeS001G027082P03LogP0 * (q11EdgeS001G027082P03LogY ^ 2)) = q11EdgeS001G027082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 0 q11EdgeS001G027082P03LogP0 q11EdgeS001G027082P03LogP1 q11EdgeS001G027082P03LogP0_exact hBridge19
theorem q11EdgeS001G027082P03LogP2_exact : (q11EdgeS001G027082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P03LogP2 := by
  have hBridge1 : q11EdgeS001G027082P03LogP2 = N3.frac (175083518339950410701257206717316265430306481) (939356341158882878071827514695619657705957707441) := rfl
  have hBridge2 : q11EdgeS001G027082P03LogP1 = N3.frac (13231912875315889514809) (969203972938040982972729) := rfl
  have hBridge3 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt4 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge8 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge10 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge9.trans hBridge8
  have hInt11 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (939356341158882878071827514695619657705957707441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13231912875315889514809 : Int) * (13231912875315889514809 : Int) * (939356341158882878071827514695619657705957707441 : Int) = (175083518339950410701257206717316265430306481 : Int) * 969203972938040982972729 * 969203972938040982972729 := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogP1 * (q11EdgeS001G027082P03LogY ^ 2)) = N3.frac (175083518339950410701257206717316265430306481) (939356341158882878071827514695619657705957707441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (939356341158882878071827514695619657705957707441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (939356341158882878071827514695619657705957707441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175083518339950410701257206717316265430306481 : Int) * 939356341158882878071827514695619657705957707441 = (175083518339950410701257206717316265430306481 : Int) * 939356341158882878071827514695619657705957707441 := rfl
  have hBridge19 : (q11EdgeS001G027082P03LogP1 * (q11EdgeS001G027082P03LogY ^ 2)) = q11EdgeS001G027082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 1 q11EdgeS001G027082P03LogP1 q11EdgeS001G027082P03LogP2 q11EdgeS001G027082P03LogP1_exact hBridge19
theorem q11EdgeS001G027082P03LogP3_exact : (q11EdgeS001G027082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P03LogP3 := by
  have hBridge1 : q11EdgeS001G027082P03LogP3 = N3.frac (2316689860577995513878962600606933998470437391845226248887258177129) (910427897855731114132351595890505274773523819471187004811082881863376489) := rfl
  have hBridge2 : q11EdgeS001G027082P03LogP2 = N3.frac (175083518339950410701257206717316265430306481) (939356341158882878071827514695619657705957707441) := rfl
  have hBridge3 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt4 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge8 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge10 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge9.trans hBridge8
  have hInt11 : (939356341158882878071827514695619657705957707441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (910427897855731114132351595890505274773523819471187004811082881863376489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (175083518339950410701257206717316265430306481 : Int) * (13231912875315889514809 : Int) * (910427897855731114132351595890505274773523819471187004811082881863376489 : Int) = (2316689860577995513878962600606933998470437391845226248887258177129 : Int) * 939356341158882878071827514695619657705957707441 * 969203972938040982972729 := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogP2 * (q11EdgeS001G027082P03LogY ^ 2)) = N3.frac (2316689860577995513878962600606933998470437391845226248887258177129) (910427897855731114132351595890505274773523819471187004811082881863376489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910427897855731114132351595890505274773523819471187004811082881863376489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (910427897855731114132351595890505274773523819471187004811082881863376489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2316689860577995513878962600606933998470437391845226248887258177129 : Int) * 910427897855731114132351595890505274773523819471187004811082881863376489 = (2316689860577995513878962600606933998470437391845226248887258177129 : Int) * 910427897855731114132351595890505274773523819471187004811082881863376489 := rfl
  have hBridge19 : (q11EdgeS001G027082P03LogP2 * (q11EdgeS001G027082P03LogY ^ 2)) = q11EdgeS001G027082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 2 q11EdgeS001G027082P03LogP2 q11EdgeS001G027082P03LogP3 q11EdgeS001G027082P03LogP2_exact hBridge19
theorem q11EdgeS001G027082P03LogP4_exact : (q11EdgeS001G027082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P03LogP4 := by
  have hBridge1 : q11EdgeS001G027082P03LogP4 = N3.frac (30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361) (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481) := rfl
  have hBridge2 : q11EdgeS001G027082P03LogP3 = N3.frac (2316689860577995513878962600606933998470437391845226248887258177129) (910427897855731114132351595890505274773523819471187004811082881863376489) := rfl
  have hBridge3 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt4 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge8 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge10 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge9.trans hBridge8
  have hInt11 : (910427897855731114132351595890505274773523819471187004811082881863376489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2316689860577995513878962600606933998470437391845226248887258177129 : Int) * (13231912875315889514809 : Int) * (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 : Int) = (30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361 : Int) * 910427897855731114132351595890505274773523819471187004811082881863376489 * 969203972938040982972729 := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogP3 * (q11EdgeS001G027082P03LogY ^ 2)) = N3.frac (30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361) (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361 : Int) * 882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 = (30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361 : Int) * 882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 := rfl
  have hBridge19 : (q11EdgeS001G027082P03LogP3 * (q11EdgeS001G027082P03LogY ^ 2)) = q11EdgeS001G027082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 3 q11EdgeS001G027082P03LogP3 q11EdgeS001G027082P03LogP4 q11EdgeS001G027082P03LogP3_exact hBridge19
theorem q11EdgeS001G027082P03LogP5_exact : (q11EdgeS001G027082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P03LogP5 := by
  have hBridge1 : q11EdgeS001G027082P03LogP5 = N3.frac (405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049) (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649) := rfl
  have hBridge2 : q11EdgeS001G027082P03LogP4 = N3.frac (30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361) (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481) := rfl
  have hBridge3 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt4 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge8 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge10 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge9.trans hBridge8
  have hInt11 : (882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30654238394295751817808199285795376910094192061736182025779265830386072697590597590603361 : Int) * (13231912875315889514809 : Int) * (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 : Int) = (405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049 : Int) * 882390335675403559011445827719589229294695654211796801260002668812206429459605820169352546768481 * 969203972938040982972729 := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogP4 * (q11EdgeS001G027082P03LogY ^ 2)) = N3.frac (405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049) (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049 : Int) * 855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 = (405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049 : Int) * 855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 := rfl
  have hBridge19 : (q11EdgeS001G027082P03LogP4 * (q11EdgeS001G027082P03LogY ^ 2)) = q11EdgeS001G027082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 4 q11EdgeS001G027082P03LogP4 q11EdgeS001G027082P03LogP5 q11EdgeS001G027082P03LogP4_exact hBridge19
theorem q11EdgeS001G027082P03LogP6_exact : (q11EdgeS001G027082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P03LogP6 := by
  have hBridge1 : q11EdgeS001G027082P03LogP6 = N3.frac (5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641) (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121) := rfl
  have hBridge2 : q11EdgeS001G027082P03LogP5 = N3.frac (405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049) (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649) := rfl
  have hBridge3 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hInt4 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge8 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge10 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge9.trans hBridge8
  have hInt11 : (855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (405614211692484637529074470685258964190364939342194717745122951363416560561227898731641487090388935123854673049 : Int) * (13231912875315889514809 : Int) * (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 : Int) = (5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641 : Int) * 855216219018732729939421546261244805268368776429279779328655507807569624984251803170485321802715328728952977353899754649 * 969203972938040982972729 := rfl
  have hBridge15 : (q11EdgeS001G027082P03LogP5 * (q11EdgeS001G027082P03LogY ^ 2)) = N3.frac (5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641) (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641 : Int) * 828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 = (5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641 : Int) * 828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 := rfl
  have hBridge19 : (q11EdgeS001G027082P03LogP5 * (q11EdgeS001G027082P03LogY ^ 2)) = q11EdgeS001G027082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03LogY ^ 2) 5 q11EdgeS001G027082P03LogP5 q11EdgeS001G027082P03LogP6 q11EdgeS001G027082P03LogP5_exact hBridge19
def q11EdgeS001G027082P03LogPositive : QI := ⟨((158265841695 : Rat) / 137438953472), ((633063366783 : Rat) / 549755813888)⟩
theorem q11EdgeS001G027082P03LogPositive_exact : logPos q11EdgeS001G027082P03LogArgument q11EdgeS001G027082P03LogK = q11EdgeS001G027082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G027082P03LogArgument q11EdgeS001G027082P03LogK q11EdgeS001G027082P03LogDown q11EdgeS001G027082P03LogUp q11EdgeS001G027082P03LogY q11EdgeS001G027082P03LogH0 q11EdgeS001G027082P03LogP6 q11EdgeS001G027082P03LogPositive
    q11EdgeS001G027082P03LogDown_exact q11EdgeS001G027082P03LogUp_exact q11EdgeS001G027082P03LogY_exact q11EdgeS001G027082P03LogH0_exact q11EdgeS001G027082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P03LogDown = N3.frac (434725761835) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G027082P03LogUp = N3.frac (869451523671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P03LogY = N3.frac (-115030052053) (984481575723) := rfl
  have hBridge7 : q11EdgeS001G027082P03LogH0 = N3.frac (47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844) (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695) := rfl
  have hBridge8 : q11EdgeS001G027082P03LogP6 = N3.frac (5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641) (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (434725761835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 434725761834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G027082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (984481575723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 984481575722 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-115030052053 : Int) * 1 < (0 : Int) * 984481575723 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 115030052052 rfl
  have hBridge16 : q11EdgeS001G027082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G027082P03LogY) = N3.frac (115030052053) (984481575723) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-115030052053) (984481575723))
  have hInt18 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-115030052053 : Int) * (47252717459229744750491705168239231366175651966620214019395237507123227308234245322975860982031002184141541236870194985844 : Int) * (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 : Int) = (-5435482548980899443934964342847287906407895549261535037133034522024682795551536315019085085625517878901558179596824532025894918137732 : Int) * 984481575723 * 47036892046030300146668185044368464289760282703610387863076052929416329374133849174376692699149343080092413754464486505695 := rfl
  have hBridge22 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0) = N3.frac (-5435482548980899443934964342847287906407895549261535037133034522024682795551536315019085085625517878901558179596824532025894918137732) (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5435482548980899443934964342847287906407895549261535037133034522024682795551536315019085085625517878901558179596824532025894918137732 : Int) * (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 : Int) = (-10870965097961798887869928685694575812815791098523070074266069044049365591103072630038170171251035757803116359193649064051789836275464 : Int) * 1 * 46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) = N3.frac (-10870965097961798887869928685694575812815791098523070074266069044049365591103072630038170171251035757803116359193649064051789836275464) (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (816016061861991667216340587725253538993217889814430213548370326954371528744939459606227445333702166791240374227272407097471550343790384639119333245305803483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115030052053 : Int) * (5367051910104892292591842662354833728155248739777192602690133953613299983310568421384645008583076455275990565789355236866275938682641 : Int) * (816016061861991667216340587725253538993217889814430213548370326954371528744939459606227445333702166791240374227272407097471550343790384639119333245305803483 : Int) = (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973 : Int) * 984481575723 * 828878957194005567006243425916568872358569631025531757988371560868245695951392306588745256781508933916015050871819033603697853916988579757967121 := rfl
  have hBridge32 : ((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) = N3.frac (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973) (816016061861991667216340587725253538993217889814430213548370326954371528744939459606227445333702166791240374227272407097471550343790384639119333245305803483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (984481575723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-115030052053 : Int) * (-115030052053 : Int) * (969203972938040982972729 : Int) = (13231912875315889514809 : Int) * 984481575723 * 984481575723 := rfl
  have hBridge37 : (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) = N3.frac (13231912875315889514809) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G027082P03LogY ^ 2) = (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogY) := pow_two q11EdgeS001G027082P03LogY
  have hBridge39 : (q11EdgeS001G027082P03LogY ^ 2) = N3.frac (13231912875315889514809) (969203972938040982972729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 969203972938040982972729 - (13231912875315889514809 : Int) * 1) * (969203972938040982972729 : Int) = (955972060062725093457920 : Int) * 1 * 969203972938040982972729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2)) = N3.frac (955972060062725093457920) (969203972938040982972729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (816016061861991667216340587725253538993217889814430213548370326954371528744939459606227445333702166791240374227272407097471550343790384639119333245305803483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (969203972938040982972729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (804875524124940405974984262682894284573604826919704256425629103344456178896791768838946327736418017298814155268976438198980502266815083205025618817020067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (955972060062725093457920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973 : Int) * 969203972938040982972729 * (804875524124940405974984262682894284573604826919704256425629103344456178896791768838946327736418017298814155268976438198980502266815083205025618817020067840 : Int) = (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973 : Int) * 816016061861991667216340587725253538993217889814430213548370326954371528744939459606227445333702166791240374227272407097471550343790384639119333245305803483 * (955972060062725093457920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))) = N3.frac (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973) (804875524124940405974984262682894284573604826919704256425629103344456178896791768838946327736418017298814155268976438198980502266815083205025618817020067840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (804875524124940405974984262682894284573604826919704256425629103344456178896791768838946327736418017298814155268976438198980502266815083205025618817020067840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973 : Int) * (402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 : Int) = (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973 : Int) * 1 * 804875524124940405974984262682894284573604826919704256425629103344456178896791768838946327736418017298814155268976438198980502266815083205025618817020067840 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2)))) = N3.frac (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973) (402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G027082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G027082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G027082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G027082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((869451523671 : Int) * 549755813888 - (434725761835 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G027082P03LogUp - q11EdgeS001G027082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (869451523670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (434725761835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (869451523670 : Int) = (1 : Int) * 1099511627776 * (434725761835 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G027082P03LogUp - q11EdgeS001G027082P03LogDown) / q11EdgeS001G027082P03LogDown) = N3.frac (1) (869451523670) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4426815382687172232862413444755918565154826548058373410340960068394508983932354728614204802550299095143477853979370410094392762467482957627640903493610373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10870965097961798887869928685694575812815791098523070074266069044049365591103072630038170171251035757803116359193649064051789836275464 : Int) * 402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 - (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973 : Int) * 46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485) * (4426815382687172232862413444755918565154826548058373410340960068394508983932354728614204802550299095143477853979370410094392762467482957627640903493610373120 : Int) = (-1039233889963643593455512209314588876450136888719608791571071644786970489397676276870769817086968157971327842019863322955113507215758924648423067419793879191 : Int) * 46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 * 402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) = N3.frac (-1039233889963643593455512209314588876450136888719608791571071644786970489397676276870769817086968157971327842019863322955113507215758924648423067419793879191) (4426815382687172232862413444755918565154826548058373410340960068394508983932354728614204802550299095143477853979370410094392762467482957627640903493610373120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G027082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4426815382687172232862413444755918565154826548058373410340960068394508983932354728614204802550299095143477853979370410094392762467482957627640903493610373120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (422174013394086097036591858363715988650782255941235867532821661796046160119281266080303650145559224619243417165696183213652874228237434160961237286912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1039233889963643593455512209314588876450136888719608791571071644786970489397676276870769817086968157971327842019863322955113507215758924648423067419793879191 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4426815382687172232862413444755918565154826548058373410340960068394508983932354728614204802550299095143477853979370410094392762467482957627640903493610373120) * (422174013394086097036591858363715988650782255941235867532821661796046160119281266080303650145559224619243417165696183213652874228237434160961237286912000000000000000000000 : Int) = (486148387219846147126356701548818812453246974529965521801528054683279071419628842905999204291915229559902966767183407861858526711277985956197238485209450632070712711166233 : Int) * 4426815382687172232862413444755918565154826548058373410340960068394508983932354728614204802550299095143477853979370410094392762467482957627640903493610373120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) + ((q11EdgeS001G027082P03LogK : Rat) * L2.lo)) = N3.frac (486148387219846147126356701548818812453246974529965521801528054683279071419628842905999204291915229559902966767183407861858526711277985956197238485209450632070712711166233) (422174013394086097036591858363715988650782255941235867532821661796046160119281266080303650145559224619243417165696183213652874228237434160961237286912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (295121025512478148857494229650394571010321769870558227356064004559633932262156981907613653503353273009565190265291360672959517497832197175176060232907358208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10870965097961798887869928685694575812815791098523070074266069044049365591103072630038170171251035757803116359193649064051789836275464 : Int) * 402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 + (617372260590518837106798167733862627305858314201733116709652656513680584513318716776893753672237916425275921263886453930035865826925630477511973 : Int) * 46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485) * (295121025512478148857494229650394571010321769870558227356064004559633932262156981907613653503353273009565190265291360672959517497832197175176060232907358208 : Int) = (-69282259330004093581501386326549287783999460727925327243908901081290542063625020267431787021191766359369240523900483512487200348619875706682046903285907719 : Int) * 46306953598588555335394532820912408391392859169992297224512307357739138040934062233501589024823895257189705685453676101170683813242485 * 402437762062470202987492131341447142286802413459852128212814551672228089448395884419473163868209008649407077634488219099490251133407541602512809408510033920 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) = N3.frac (-69282259330004093581501386326549287783999460727925327243908901081290542063625020267431787021191766359369240523900483512487200348619875706682046903285907719) (295121025512478148857494229650394571010321769870558227356064004559633932262156981907613653503353273009565190265291360672959517497832197175176060232907358208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (295121025512478148857494229650394571010321769870558227356064004559633932262156981907613653503353273009565190265291360672959517497832197175176060232907358208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (869451523670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1475605127562390744287471148251972855051608849352791136780320022798169661310784909538068267516766365047825951326456803364797587489160985875880301164536791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-69282259330004093581501386326549287783999460727925327243908901081290542063625020267431787021191766359369240523900483512487200348619875706682046903285907719 : Int) * 869451523670 + (1 : Int) * 295121025512478148857494229650394571010321769870558227356064004559633932262156981907613653503353273009565190265291360672959517497832197175176060232907358208) * (1475605127562390744287471148251972855051608849352791136780320022798169661310784909538068267516766365047825951326456803364797587489160985875880301164536791040 : Int) = (-346411296648323300109889204853649642506360888331495408076414473439295872518436655296539915956430784518547312701303298246921217301264670272786592534197896483 : Int) * 295121025512478148857494229650394571010321769870558227356064004559633932262156981907613653503353273009565190265291360672959517497832197175176060232907358208 * 869451523670 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) + ((q11EdgeS001G027082P03LogUp - q11EdgeS001G027082P03LogDown) / q11EdgeS001G027082P03LogDown)) = N3.frac (-346411296648323300109889204853649642506360888331495408076414473439295872518436655296539915956430784518547312701303298246921217301264670272786592534197896483) (1475605127562390744287471148251972855051608849352791136780320022798169661310784909538068267516766365047825951326456803364797587489160985875880301164536791040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G027082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1475605127562390744287471148251972855051608849352791136780320022798169661310784909538068267516766365047825951326456803364797587489160985875880301164536791040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (140724671131362032345530619454571996216927418647078622510940553932015386706427088693434550048519741539747805721898727737884291409412478053653745762304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-346411296648323300109889204853649642506360888331495408076414473439295872518436655296539915956430784518547312701303298246921217301264670272786592534197896483 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1475605127562390744287471148251972855051608849352791136780320022798169661310784909538068267516766365047825951326456803364797587489160985875880301164536791040) * (140724671131362032345530619454571996216927418647078622510940553932015386706427088693434550048519741539747805721898727737884291409412478053653745762304000000000000000000000 : Int) = (162049462407209003093286014313747299329965529323004585086750306836476007289636471014275528703738325480873185676883542290566713843917017258653857891108354082647866513736269 : Int) * 1475605127562390744287471148251972855051608849352791136780320022798169661310784909538068267516766365047825951326456803364797587489160985875880301164536791040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) + ((q11EdgeS001G027082P03LogUp - q11EdgeS001G027082P03LogDown) / q11EdgeS001G027082P03LogDown)) + ((q11EdgeS001G027082P03LogK : Rat) * L2.hi)) = N3.frac (162049462407209003093286014313747299329965529323004585086750306836476007289636471014275528703738325480873185676883542290566713843917017258653857891108354082647866513736269) (140724671131362032345530619454571996216927418647078622510940553932015386706427088693434550048519741539747805721898727737884291409412478053653745762304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (422174013394086097036591858363715988650782255941235867532821661796046160119281266080303650145559224619243417165696183213652874228237434160961237286912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266126733560 : Int) * 422174013394086097036591858363715988650782255941235867532821661796046160119281266080303650145559224619243417165696183213652874228237434160961237286912000000000000000000000 ≤ (486148387219846147126356701548818812453246974529965521801528054683279071419628842905999204291915229559902966767183407861858526711277985956197238485209450632070712711166233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200273336833196247406101676599871608304731096310980669103944311063538824178490055022559923324620596262119461269367206638665885599882885934748465600061402590838977156087808 rfl
  have hInt115 : (486148387219846147126356701548818812453246974529965521801528054683279071419628842905999204291915229559902966767183407861858526711277985956197238485209450632070712711166233 : Int) * 1099511627776 < ((1266126733560 : Int)+1) * 422174013394086097036591858363715988650782255941235867532821661796046160119281266080303650145559224619243417165696183213652874228237434160961237286912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221900676560889849630490181763844380346051159630255198428877350732507335940791211057743726820938628357123955896328976574986988628354548226212771686850597409161022843912191 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) + ((q11EdgeS001G027082P03LogK : Rat) * L2.lo))) = N3.frac (1266126733560) 1099511627776 := root129_rdn_cert (1266126733560 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (140724671131362032345530619454571996216927418647078622510940553932015386706427088693434550048519741539747805721898727737884291409412478053653745762304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266126733566 : Int)-1) * 140724671131362032345530619454571996216927418647078622510940553932015386706427088693434550048519741539747805721898727737884291409412478053653745762304000000000000000000000 < (162049462407209003093286014313747299329965529323004585086750306836476007289636471014275528703738325480873185676883542290566713843917017258653857891108354082647866513736269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15827305034566138135245185354463547593302782327482014006837178668584740951497784362524886692441464877059018189243721924382708104322576841804525670570946731727391759007743 rfl
  have hInt119 : (162049462407209003093286014313747299329965529323004585086750306836476007289636471014275528703738325480873185676883542290566713843917017258653857891108354082647866513736269 : Int) * 1099511627776 ≤ (1266126733566 : Int) * 140724671131362032345530619454571996216927418647078622510940553932015386706427088693434550048519741539747805721898727737884291409412478053653745762304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124897366096795894210285434100108448623624636319596608504103375263430645754929304330909663356078276662688787532655005813501583305089901211849220091733053268272608240992256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) + ((q11EdgeS001G027082P03LogUp - q11EdgeS001G027082P03LogDown) / q11EdgeS001G027082P03LogDown)) + ((q11EdgeS001G027082P03LogK : Rat) * L2.hi))) = N3.frac (1266126733566) 1099511627776 := root129_rup_cert (1266126733566 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G027082P03LogPositive.lo = N3.frac (158265841695) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G027082P03LogPositive.hi = N3.frac (633063366783) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266126733560 : Int) * 137438953472 = (158265841695 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) + ((q11EdgeS001G027082P03LogK : Rat) * L2.lo))) = q11EdgeS001G027082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266126733566 : Int) * 549755813888 = (633063366783 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G027082P03LogY * q11EdgeS001G027082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G027082P03LogY) * q11EdgeS001G027082P03LogP6) / ((1 : Rat) - (q11EdgeS001G027082P03LogY ^ 2))))) + ((q11EdgeS001G027082P03LogUp - q11EdgeS001G027082P03LogDown) / q11EdgeS001G027082P03LogDown)) + ((q11EdgeS001G027082P03LogK : Rat) * L2.hi))) = q11EdgeS001G027082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G027082P03LogValue : QI := ⟨((158265841695 : Rat) / 137438953472), ((633063366783 : Rat) / 549755813888)⟩
theorem q11EdgeS001G027082P03LogValue_exact : logI q11EdgeS001G027082P03LogArgument = q11EdgeS001G027082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G027082P03LogArgument q11EdgeS001G027082P03LogK q11EdgeS001G027082P03LogPositive q11EdgeS001G027082P03LogValue q11EdgeS001G027082P03LogK_exact q11EdgeS001G027082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P03LogArgument = N3.frac (19409517502227563877042641427975424636801) (6136336990105159571345838899617876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6136336990105159571345838899617876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6136336990105159571345838899617876562499 rfl
  have hInt7 : (0 : Int) * 6136336990105159571345838899617876562500 < (19409517502227563877042641427975424636801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19409517502227563877042641427975424636800 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G027082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P03LogPositive.lo = N3.frac (158265841695) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G027082P03LogPositive.hi = N3.frac (633063366783) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G027082P03LogValue.lo = N3.frac (158265841695) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G027082P03LogValue.hi = N3.frac (633063366783) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158265841695 : Int) * 137438953472 = (158265841695 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G027082P03LogPositive.lo = q11EdgeS001G027082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (633063366783 : Int) * 549755813888 = (633063366783 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G027082P03LogPositive.hi = q11EdgeS001G027082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G027082P03AtanMagnitude : Rat := ((139009257341799257151 : Rat) / 9270591971875000000)
def q11EdgeS001G027082P03AtanReduced : Rat := ((9270591971875000000 : Rat) / 139009257341799257151)
def q11EdgeS001G027082P03AtanRatio : Rat := ((9270591971875000000 : Rat) / 139009257341799257151)
def q11EdgeS001G027082P03AtanDown : Rat := ((9165867677 : Rat) / 137438953472)
def q11EdgeS001G027082P03AtanUp : Rat := ((73326941417 : Rat) / 1099511627776)
def q11EdgeS001G027082P03AtanIndex : Nat := 0
theorem q11EdgeS001G027082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G027082P03AtanArgument = q11EdgeS001G027082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G027082P03AtanArgument = N3.frac (139009257341799257151) (9270591971875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9270591971875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9270591971874999999 rfl
  have hInt5 : (0 : Int) * 9270591971875000000 ≤ (139009257341799257151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139009257341799257151 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G027082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G027082P03AtanMagnitude = N3.frac (139009257341799257151) (9270591971875000000) := rfl
  have hInt8 : (9270591971875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9270591971875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139009257341799257151 : Int) * 9270591971875000000 = (139009257341799257151 : Int) * 9270591971875000000 := rfl
  have hBridge11 : q11EdgeS001G027082P03AtanArgument = q11EdgeS001G027082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G027082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G027082P03AtanMagnitude = q11EdgeS001G027082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G027082P03AtanMagnitude = N3.frac (139009257341799257151) (9270591971875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9270591971875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9270591971874999999 rfl
  have hInt5 : (1 : Int) * 9270591971875000000 < (139009257341799257151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129738665369924257150 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9270591971875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9270591971875000000 * (139009257341799257151 : Int) = (9270591971875000000 : Int) * 1 * (139009257341799257151 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G027082P03AtanMagnitude) = N3.frac (9270591971875000000) (139009257341799257151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G027082P03AtanReduced = N3.frac (9270591971875000000) (139009257341799257151) := rfl
  have hInt14 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9270591971875000000 : Int) * 139009257341799257151 = (9270591971875000000 : Int) * 139009257341799257151 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G027082P03AtanMagnitude) = q11EdgeS001G027082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G027082P03AtanIndex_exact : atIdx q11EdgeS001G027082P03AtanReduced = q11EdgeS001G027082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G027082P03AtanReduced = N3.frac (9270591971875000000) (139009257341799257151) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139009257341799257151 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139009257341799257150 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9270591971875000000 : Int) * 8 < (1 : Int) * 139009257341799257151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64844521566799257150 rfl
  have hBridge13 : q11EdgeS001G027082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G027082P03AtanIndex]
theorem q11EdgeS001G027082P03AtanRatio_exact : (q11EdgeS001G027082P03AtanReduced - (q11EdgeS001G027082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G027082P03AtanReduced * ((q11EdgeS001G027082P03AtanIndex : Rat) / 4)) = q11EdgeS001G027082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G027082P03AtanReduced = N3.frac (9270591971875000000) (139009257341799257151) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G027082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G027082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G027082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9270591971875000000 : Int) * 1 - (0 : Int) * 139009257341799257151) * (139009257341799257151 : Int) = (9270591971875000000 : Int) * 139009257341799257151 * 1 := rfl
  have hBridge16 : (q11EdgeS001G027082P03AtanReduced - ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (9270591971875000000) (139009257341799257151) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9270591971875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139009257341799257151 * 1 := rfl
  have hBridge22 : (q11EdgeS001G027082P03AtanReduced * ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G027082P03AtanReduced * ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9270591971875000000 : Int) * 1 * (139009257341799257151 : Int) = (9270591971875000000 : Int) * 139009257341799257151 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P03AtanReduced - ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P03AtanReduced * ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9270591971875000000) (139009257341799257151) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G027082P03AtanRatio = N3.frac (9270591971875000000) (139009257341799257151) := rfl
  have hInt35 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139009257341799257151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9270591971875000000 : Int) * 139009257341799257151 = (9270591971875000000 : Int) * 139009257341799257151 := rfl
  have hBridge38 : ((q11EdgeS001G027082P03AtanReduced - ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G027082P03AtanReduced * ((q11EdgeS001G027082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G027082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G027082P03AtanDown_exact : rdn q11EdgeS001G027082P03AtanRatio = q11EdgeS001G027082P03AtanDown := by
  have hBridge1 : q11EdgeS001G027082P03AtanRatio = N3.frac (9270591971875000000) (139009257341799257151) := rfl
  have hInt2 : 0 < (139009257341799257151 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (73326941416 : Int) * 139009257341799257151 ≤ (9270591971875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59616843656303934184 rfl
  have hInt4 : (9270591971875000000 : Int) * 1099511627776 < ((73326941416 : Int)+1) * 139009257341799257151 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79392413685495322966 rfl
  have hBridge5 : (rdn q11EdgeS001G027082P03AtanRatio) = N3.frac (73326941416) 1099511627776 := root129_rdn_cert (73326941416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73326941416 : Int) * 137438953472 = (9165867677 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G027082P03AtanRatio) = q11EdgeS001G027082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G027082P03AtanUp_exact : rup q11EdgeS001G027082P03AtanRatio = q11EdgeS001G027082P03AtanUp := by
  have hBridge1 : q11EdgeS001G027082P03AtanRatio = N3.frac (9270591971875000000) (139009257341799257151) := rfl
  have hInt2 : 0 < (139009257341799257151 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((73326941417 : Int)-1) * 139009257341799257151 < (9270591971875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59616843656303934183 rfl
  have hInt4 : (9270591971875000000 : Int) * 1099511627776 ≤ (73326941417 : Int) * 139009257341799257151 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79392413685495322967 rfl
  have hBridge5 : (rup q11EdgeS001G027082P03AtanRatio) = N3.frac (73326941417) 1099511627776 := root129_rup_cert (73326941417 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G027082P03AtanUp = N3.frac (73326941417) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73326941417 : Int) * 1099511627776 = (73326941417 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G027082P03AtanRatio) = q11EdgeS001G027082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G027082P03AtanH0 : Rat := ((8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G027082P03AtanH1 : Rat := ((146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G027082P03AtanH2 : Rat := ((4656023344846188252618030189598916818015592775485907677417966256491197 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G027082P03AtanH3 : Rat := ((35202628897974396810328592172455248693731891055 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G027082P03AtanH4 : Rat := ((207028007073813929015663 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G027082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G027082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G027082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G027082P03AtanP1 : Rat := ((84013130272273376329 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G027082P03AtanP2 : Rat := ((7058206058145977196267190997593257516241 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G027082P03AtanP3 : Rat := ((592981985051567135444238337192341219358862181322493622459289 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G027082P03AtanP4 : Rat := ((49818272759248573626067194313541617243494123166604451424308307445130440378770081 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G027082P03AtanP5 : Rat := ((4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G027082P03AtanP6 : Rat := ((351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G027082P03AtanH6_exact : hsum (-q11EdgeS001G027082P03AtanDown ^ 2) 6 0 = q11EdgeS001G027082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge8 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (-84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G027082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G027082P03AtanH5_exact : hsum (-q11EdgeS001G027082P03AtanDown ^ 2) 5 1 = q11EdgeS001G027082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge8 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (-84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-84013130272273376329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH6)) = q11EdgeS001G027082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P03AtanDown ^ 2) 5 0 q11EdgeS001G027082P03AtanH6 q11EdgeS001G027082P03AtanH5 q11EdgeS001G027082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_94ed0e8ed635e681 : q11EdgeS001G027082P03AtanH4 = N3.frac (207028007073813929015663) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanH4_exact : hsum (-q11EdgeS001G027082P03AtanDown ^ 2) 4 2 = q11EdgeS001G027082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge8 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (-84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P03AtanH4 = N3.frac (207028007073813929015663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_94ed0e8ed635e681
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84013130272273376329 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-84013130272273376329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH5) = N3.frac (-84013130272273376329) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-84013130272273376329 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207028007073813929015663 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH5)) = N3.frac (207028007073813929015663) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207028007073813929015663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207028007073813929015663 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH5)) = q11EdgeS001G027082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P03AtanDown ^ 2) 4 1 q11EdgeS001G027082P03AtanH5 q11EdgeS001G027082P03AtanH4 q11EdgeS001G027082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf14c73196e0e3ff : q11EdgeS001G027082P03AtanH3 = N3.frac (35202628897974396810328592172455248693731891055) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanH3_exact : hsum (-q11EdgeS001G027082P03AtanDown ^ 2) 3 3 = q11EdgeS001G027082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge8 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (-84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P03AtanH3 = N3.frac (35202628897974396810328592172455248693731891055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cf14c73196e0e3ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P03AtanH4 = N3.frac (207028007073813929015663) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_94ed0e8ed635e681
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-84013130272273376329 : Int) * (207028007073813929015663 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-17393070928301463694855081631393704534441127 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH4) = N3.frac (-17393070928301463694855081631393704534441127) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-17393070928301463694855081631393704534441127 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35202628897974396810328592172455248693731891055 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH4)) = N3.frac (35202628897974396810328592172455248693731891055) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35202628897974396810328592172455248693731891055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35202628897974396810328592172455248693731891055 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH4)) = q11EdgeS001G027082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P03AtanDown ^ 2) 3 2 q11EdgeS001G027082P03AtanH4 q11EdgeS001G027082P03AtanH3 q11EdgeS001G027082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8ad2c95c5b5e6467 : q11EdgeS001G027082P03AtanH2 = N3.frac (4656023344846188252618030189598916818015592775485907677417966256491197) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanH2_exact : hsum (-q11EdgeS001G027082P03AtanDown ^ 2) 2 4 = q11EdgeS001G027082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge8 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (-84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P03AtanH2 = N3.frac (4656023344846188252618030189598916818015592775485907677417966256491197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8ad2c95c5b5e6467
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P03AtanH3 = N3.frac (35202628897974396810328592172455248693731891055) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_cf14c73196e0e3ff
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-84013130272273376329 : Int) * (35202628897974396810328592172455248693731891055 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2957483047532018361606034845446839238408499143849300986646843837095 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH3) = N3.frac (-2957483047532018361606034845446839238408499143849300986646843837095) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2957483047532018361606034845446839238408499143849300986646843837095 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4656023344846188252618030189598916818015592775485907677417966256491197 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH3)) = N3.frac (4656023344846188252618030189598916818015592775485907677417966256491197) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4656023344846188252618030189598916818015592775485907677417966256491197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4656023344846188252618030189598916818015592775485907677417966256491197 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH3)) = q11EdgeS001G027082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P03AtanDown ^ 2) 2 3 q11EdgeS001G027082P03AtanH3 q11EdgeS001G027082P03AtanH2 q11EdgeS001G027082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a2745b2354a72e5f : q11EdgeS001G027082P03AtanH1 = N3.frac (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanH1_exact : hsum (-q11EdgeS001G027082P03AtanDown ^ 2) 1 5 = q11EdgeS001G027082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge8 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (-84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P03AtanH1 = N3.frac (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a2745b2354a72e5f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P03AtanH2 = N3.frac (4656023344846188252618030189598916818015592775485907677417966256491197) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_8ad2c95c5b5e6467
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-84013130272273376329 : Int) * (4656023344846188252618030189598916818015592775485907677417966256491197 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-391167095821308840039586967388946299794479438236285073620801810331980538996061019856675813 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH2) = N3.frac (-391167095821308840039586967388946299794479438236285073620801810331980538996061019856675813) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-391167095821308840039586967388946299794479438236285073620801810331980538996061019856675813 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH2)) = N3.frac (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH2)) = q11EdgeS001G027082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P03AtanDown ^ 2) 1 4 q11EdgeS001G027082P03AtanH2 q11EdgeS001G027082P03AtanH1 q11EdgeS001G027082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ec38916c2571fa1d : q11EdgeS001G027082P03AtanH0 = N3.frac (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanH0_exact : hsum (-q11EdgeS001G027082P03AtanDown ^ 2) 0 6 = q11EdgeS001G027082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge8 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (-84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G027082P03AtanH0 = N3.frac (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec38916c2571fa1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G027082P03AtanH1 = N3.frac (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a2745b2354a72e5f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-84013130272273376329 : Int) * (146657367445824405512463836164663039701108395229523488019175586877437419537669807457757322267 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-12321144516614710335488722769748305524668680572526290409757758057950161328692745959950164101756295885958222417843 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH1) = N3.frac (-12321144516614710335488722769748305524668680572526290409757758057950161328692745959950164101756295885958222417843) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-12321144516614710335488722769748305524668680572526290409757758057950161328692745959950164101756295885958222417843 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH1)) = N3.frac (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G027082P03AtanDown ^ 2)) * q11EdgeS001G027082P03AtanH1)) = q11EdgeS001G027082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G027082P03AtanDown ^ 2) 0 5 q11EdgeS001G027082P03AtanH1 q11EdgeS001G027082P03AtanH0 q11EdgeS001G027082P03AtanH1_exact hBridge33
theorem q11EdgeS001G027082P03AtanP0_exact : (q11EdgeS001G027082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G027082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G027082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_178840636190d6dc : q11EdgeS001G027082P03AtanP1 = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanP1_exact : (q11EdgeS001G027082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G027082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G027082P03AtanP1 = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_178840636190d6dc
  have hBridge2 : q11EdgeS001G027082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge10 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (84013130272273376329 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03AtanP0 * (q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84013130272273376329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (84013130272273376329 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P03AtanP0 * (q11EdgeS001G027082P03AtanDown ^ 2)) = q11EdgeS001G027082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03AtanDown ^ 2) 0 q11EdgeS001G027082P03AtanP0 q11EdgeS001G027082P03AtanP1 q11EdgeS001G027082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b4730665eeab35d0 : q11EdgeS001G027082P03AtanP2 = N3.frac (7058206058145977196267190997593257516241) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanP2_exact : (q11EdgeS001G027082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G027082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G027082P03AtanP2 = N3.frac (7058206058145977196267190997593257516241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b4730665eeab35d0
  have hBridge2 : q11EdgeS001G027082P03AtanP1 = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_178840636190d6dc
  have hBridge3 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge10 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84013130272273376329 : Int) * (84013130272273376329 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (7058206058145977196267190997593257516241 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03AtanP1 * (q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (7058206058145977196267190997593257516241) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7058206058145977196267190997593257516241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (7058206058145977196267190997593257516241 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P03AtanP1 * (q11EdgeS001G027082P03AtanDown ^ 2)) = q11EdgeS001G027082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03AtanDown ^ 2) 1 q11EdgeS001G027082P03AtanP1 q11EdgeS001G027082P03AtanP2 q11EdgeS001G027082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9153751dfad6932 : q11EdgeS001G027082P03AtanP3 = N3.frac (592981985051567135444238337192341219358862181322493622459289) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanP3_exact : (q11EdgeS001G027082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G027082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G027082P03AtanP3 = N3.frac (592981985051567135444238337192341219358862181322493622459289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b9153751dfad6932
  have hBridge2 : q11EdgeS001G027082P03AtanP2 = N3.frac (7058206058145977196267190997593257516241) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b4730665eeab35d0
  have hBridge3 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge10 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7058206058145977196267190997593257516241 : Int) * (84013130272273376329 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (592981985051567135444238337192341219358862181322493622459289 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03AtanP2 * (q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (592981985051567135444238337192341219358862181322493622459289) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (592981985051567135444238337192341219358862181322493622459289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (592981985051567135444238337192341219358862181322493622459289 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P03AtanP2 * (q11EdgeS001G027082P03AtanDown ^ 2)) = q11EdgeS001G027082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03AtanDown ^ 2) 2 q11EdgeS001G027082P03AtanP2 q11EdgeS001G027082P03AtanP3 q11EdgeS001G027082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_77924462b0032dc5 : q11EdgeS001G027082P03AtanP4 = N3.frac (49818272759248573626067194313541617243494123166604451424308307445130440378770081) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanP4_exact : (q11EdgeS001G027082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G027082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G027082P03AtanP4 = N3.frac (49818272759248573626067194313541617243494123166604451424308307445130440378770081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_77924462b0032dc5
  have hBridge2 : q11EdgeS001G027082P03AtanP3 = N3.frac (592981985051567135444238337192341219358862181322493622459289) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_b9153751dfad6932
  have hBridge3 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge10 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (592981985051567135444238337192341219358862181322493622459289 : Int) * (84013130272273376329 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (49818272759248573626067194313541617243494123166604451424308307445130440378770081 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03AtanP3 * (q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (49818272759248573626067194313541617243494123166604451424308307445130440378770081) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49818272759248573626067194313541617243494123166604451424308307445130440378770081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (49818272759248573626067194313541617243494123166604451424308307445130440378770081 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P03AtanP3 * (q11EdgeS001G027082P03AtanDown ^ 2)) = q11EdgeS001G027082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03AtanDown ^ 2) 3 q11EdgeS001G027082P03AtanP3 q11EdgeS001G027082P03AtanP4 q11EdgeS001G027082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8149f4b007471376 : q11EdgeS001G027082P03AtanP5 = N3.frac (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanP5_exact : (q11EdgeS001G027082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G027082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G027082P03AtanP5 = N3.frac (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8149f4b007471376
  have hBridge2 : q11EdgeS001G027082P03AtanP4 = N3.frac (49818272759248573626067194313541617243494123166604451424308307445130440378770081) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_77924462b0032dc5
  have hBridge3 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge10 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49818272759248573626067194313541617243494123166604451424308307445130440378770081 : Int) * (84013130272273376329 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03AtanP4 * (q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P03AtanP4 * (q11EdgeS001G027082P03AtanDown ^ 2)) = q11EdgeS001G027082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03AtanDown ^ 2) 4 q11EdgeS001G027082P03AtanP4 q11EdgeS001G027082P03AtanP5 q11EdgeS001G027082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_db474698d51e915d : q11EdgeS001G027082P03AtanP6 = N3.frac (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanP6_exact : (q11EdgeS001G027082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G027082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G027082P03AtanP6 = N3.frac (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_db474698d51e915d
  have hBridge2 : q11EdgeS001G027082P03AtanP5 = N3.frac (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_8149f4b007471376
  have hBridge3 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9165867677 : Int) * (9165867677 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (84013130272273376329 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G027082P03AtanDown ^ 2) = (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanDown) := pow_two q11EdgeS001G027082P03AtanDown
  have hBridge10 : (q11EdgeS001G027082P03AtanDown ^ 2) = N3.frac (84013130272273376329) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4185389039262398445401010686745489971459998996373102459929869961205007406027892966905893566278812649 : Int) * (84013130272273376329 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G027082P03AtanP5 * (q11EdgeS001G027082P03AtanDown ^ 2)) = N3.frac (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G027082P03AtanP5 * (q11EdgeS001G027082P03AtanDown ^ 2)) = q11EdgeS001G027082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G027082P03AtanDown ^ 2) 5 q11EdgeS001G027082P03AtanP5 q11EdgeS001G027082P03AtanP6 q11EdgeS001G027082P03AtanP5_exact hBridge19
def q11EdgeS001G027082P03AtanSeries : QI := ⟨((18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Rat) / (45045 * 2 ^ 481)), ((18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G027082P03AtanShifted : QI := ⟨((18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Rat) / (45045 * 2 ^ 481)), ((18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G027082P03AtanPositive : QI := ⟨((8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639 : Rat) / (859165191650390625 * 2 ^ 481)), ((8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G027082P03AtanValue : QI := ⟨((206736288207 : Rat) / 137438953472), ((826945152829 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b2fbcd87530dafc9 : q11EdgeS001G027082P03AtanSeries.lo = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1206adfac2095cea : q11EdgeS001G027082P03AtanSeries.hi = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanSeries_exact : atser q11EdgeS001G027082P03AtanRatio = q11EdgeS001G027082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G027082P03AtanRatio q11EdgeS001G027082P03AtanDown q11EdgeS001G027082P03AtanUp q11EdgeS001G027082P03AtanH0 q11EdgeS001G027082P03AtanP6 q11EdgeS001G027082P03AtanSeries
    q11EdgeS001G027082P03AtanDown_exact q11EdgeS001G027082P03AtanUp_exact q11EdgeS001G027082P03AtanH0_exact q11EdgeS001G027082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P03AtanDown = N3.frac (9165867677) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G027082P03AtanUp = N3.frac (73326941417) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G027082P03AtanH0 = N3.frac (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ec38916c2571fa1d
  have hBridge7 : q11EdgeS001G027082P03AtanP6 = N3.frac (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_db474698d51e915d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (9165867677 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9165867677 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G027082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9165867677 : Int) * (8320683705978189395532850751534305761528633112162017942039023775493772613221956348800208074007144625463832182026317 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (76266285831166057847498724895153451336230168352757755842029547496432875110318952524172764916416510789603210529787399353655609 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanH0) = N3.frac (76266285831166057847498724895153451336230168352757755842029547496432875110318952524172764916416510789603210529787399353655609) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9165867677 : Int) * (351627634595696989675635781460752067915170708724986761778863988099572370748787767235415138799246205025532430520462385521 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (3222972370280666000954112723715743223414571977039538042041788450301183050568574082636091270396479382608442664622754466541246704717 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanP6) = N3.frac (3222972370280666000954112723715743223414571977039538042041788450301183050568574082636091270396479382608442664622754466541246704717) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3222972370280666000954112723715743223414571977039538042041788450301183050568574082636091270396479382608442664622754466541246704717 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (3222972370280666000954112723715743223414571977039538042041788450301183050568574082636091270396479382608442664622754466541246704717 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanP6) / (13 : Rat)) = N3.frac (3222972370280666000954112723715743223414571977039538042041788450301183050568574082636091270396479382608442664622754466541246704717) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((76266285831166057847498724895153451336230168352757755842029547496432875110318952524172764916416510789603210529787399353655609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (3222972370280666000954112723715743223414571977039538042041788450301183050568574082636091270396479382608442664622754466541246704717 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanH0) - ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanP6) / (13 : Rat))) = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((76266285831166057847498724895153451336230168352757755842029547496432875110318952524172764916416510789603210529787399353655609 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (3222972370280666000954112723715743223414571977039538042041788450301183050568574082636091270396479382608442664622754466541246704717 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18728182303066856243315637827993293865823551952761255529313937477728445391003659100131129992889202506546087630461542590767403242501510608534720929333 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanH0) + ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanP6) / (13 : Rat))) = N3.frac (18728182303066856243315637827993293865823551952761255529313937477728445391003659100131129992889202506546087630461542590767403242501510608534720929333) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((73326941417 : Int) * 137438953472 - (9165867677 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G027082P03AtanUp - q11EdgeS001G027082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((18728182303066856243315637827993293865823551952761255529313937477728445391003659100131129992889202506546087630461542590767403242501510608534720929333 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanH0) + ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P03AtanUp - q11EdgeS001G027082P03AtanDown)) = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G027082P03AtanSeries.lo = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2fbcd87530dafc9
  have hBridge52 : q11EdgeS001G027082P03AtanSeries.hi = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1206adfac2095cea
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanH0) - ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanP6) / (13 : Rat))) = q11EdgeS001G027082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanH0) + ((q11EdgeS001G027082P03AtanDown * q11EdgeS001G027082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G027082P03AtanUp - q11EdgeS001G027082P03AtanDown)) = q11EdgeS001G027082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f1a6b869176c31c5 : q11EdgeS001G027082P03AtanShifted.lo = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d8eddafd28b58594 : q11EdgeS001G027082P03AtanShifted.hi = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanShifted_exact : atanS q11EdgeS001G027082P03AtanReduced = q11EdgeS001G027082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G027082P03AtanReduced q11EdgeS001G027082P03AtanRatio q11EdgeS001G027082P03AtanIndex q11EdgeS001G027082P03AtanSeries q11EdgeS001G027082P03AtanShifted
    q11EdgeS001G027082P03AtanIndex_exact q11EdgeS001G027082P03AtanRatio_exact q11EdgeS001G027082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P03AtanSeries.lo = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b2fbcd87530dafc9
  have hBridge5 : q11EdgeS001G027082P03AtanSeries.hi = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_1206adfac2095cea
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G027082P03AtanSeries.lo) = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G027082P03AtanSeries.hi) = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G027082P03AtanShifted.lo = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1a6b869176c31c5
  have hBridge17 : q11EdgeS001G027082P03AtanShifted.hi = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d8eddafd28b58594
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G027082P03AtanSeries.lo) = q11EdgeS001G027082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G027082P03AtanSeries.hi) = q11EdgeS001G027082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G027082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ed2a2dd841656dfd : q11EdgeS001G027082P03AtanPositive.lo = N3.frac (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_130acef548fa67b8 : q11EdgeS001G027082P03AtanPositive.hi = N3.frac (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G027082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G027082P03AtanPositive_exact : atanP q11EdgeS001G027082P03AtanMagnitude = q11EdgeS001G027082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G027082P03AtanMagnitude q11EdgeS001G027082P03AtanReduced q11EdgeS001G027082P03AtanShifted q11EdgeS001G027082P03AtanPositive
    q11EdgeS001G027082P03AtanReduced_exact q11EdgeS001G027082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P03AtanMagnitude = N3.frac (139009257341799257151) (9270591971875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9270591971875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9270591971874999999 rfl
  have hInt7 : (1 : Int) * 9270591971875000000 < (139009257341799257151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129738665369924257150 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G027082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G027082P03AtanShifted.lo = N3.frac (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f1a6b869176c31c5
  have hBridge24 : q11EdgeS001G027082P03AtanShifted.hi = N3.frac (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d8eddafd28b58594
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (18728182303322641011564822299749499263685389173464066272221439368551724500551252043358223816765985911853911691482515620343608398634448625178165829173 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P03AtanShifted.hi) = N3.frac (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (18728182303066833908117111782977907253822376602660717266330136593729814041409698512932589552670809838433583782859421114259737406813057477695057240523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P03AtanShifted.lo) = N3.frac (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G027082P03AtanPositive.lo = N3.frac (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ed2a2dd841656dfd
  have hBridge46 : q11EdgeS001G027082P03AtanPositive.hi = N3.frac (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_130acef548fa67b8
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G027082P03AtanShifted.hi) = q11EdgeS001G027082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G027082P03AtanShifted.lo) = q11EdgeS001G027082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G027082P03AtanValue_exact : atanI q11EdgeS001G027082P03AtanArgument = q11EdgeS001G027082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G027082P03AtanArgument q11EdgeS001G027082P03AtanMagnitude q11EdgeS001G027082P03AtanPositive q11EdgeS001G027082P03AtanValue
    q11EdgeS001G027082P03AtanMagnitude_exact q11EdgeS001G027082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P03AtanArgument = N3.frac (139009257341799257151) (9270591971875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9270591971875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9270591971874999999 rfl
  have hInt7 : (0 : Int) * 9270591971875000000 ≤ (139009257341799257151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139009257341799257151 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G027082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G027082P03AtanPositive.lo = N3.frac (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ed2a2dd841656dfd
  have hBridge10 : q11EdgeS001G027082P03AtanPositive.hi = N3.frac (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_130acef548fa67b8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1653890305656 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3242770082167484899229314348208431727767361525786665232030825126059377511177448466419919923845389719029019893543764478754990438431181014286563897393967892858404864 rfl
  have hInt13 : (8068846674765538354733812911027159101625702271861596716958861698478974176647243500875551509254519925638767912717395876626818149615940025006189080651554672565356639 : Int) * 1099511627776 < ((1653890305656 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2121425300865652233895382277159044782946048025312868821407389185400158849568414202888520796235748733153536415674213477190041836367156571605992902606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G027082P03AtanPositive.lo) = N3.frac (1653890305656) 1099511627776 := root129_rdn_cert (1653890305656 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1653890305658 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3243238514720053809326737096472146584627642481036433339627773135151085780001452651078459195963506670857933032326146842517287720619843121661136603411404597911093247 rfl
  have hInt17 : (8068846674770417488050881052034800526004838415411776785324259319789882431538563935119495352406500125395457361889378536243151444159111502529351219195536900045600673 : Int) * 1099511627776 ≤ (1653890305658 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2120956868313083323797959528895329926085767070063100713810441176308450580744410018229981524117631781324623276891831113427744554178494464231420196588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G027082P03AtanPositive.hi) = N3.frac (1653890305658) 1099511627776 := root129_rup_cert (1653890305658 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G027082P03AtanValue.lo = N3.frac (206736288207) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G027082P03AtanValue.hi = N3.frac (826945152829) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653890305656 : Int) * 137438953472 = (206736288207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G027082P03AtanPositive.lo) = q11EdgeS001G027082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653890305658 : Int) * 549755813888 = (826945152829 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G027082P03AtanPositive.hi) = q11EdgeS001G027082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G027082P03 : EV := ⟨⟨((-632006463231 : Rat) / 1099511627776), ((-79000807903 : Rat) / 137438953472)⟩, ⟨((158265841695 : Rat) / 274877906944), ((633063366783 : Rat) / 1099511627776)⟩, ⟨((206736288207 : Rat) / 137438953472), ((826945152829 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G027082P03AtU_exact : edge q11EdgeS001G027082P03U q11EdgeS001G027082Y = q11EdgeS001G027082P03 := by
  refine q11Edge082_exact q11EdgeS001G027082P03U q11EdgeS001G027082Y q11EdgeS001G027082P03LogArgument q11EdgeS001G027082P03AtanArgument q11EdgeS001G027082P03LogValue q11EdgeS001G027082P03AtanValue q11EdgeS001G027082P03
    q11EdgeS001G027082P03LogArgument_exact q11EdgeS001G027082P03AtanArgument_exact q11EdgeS001G027082P03LogValue_exact q11EdgeS001G027082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G027082P03U = N3.frac (139009257341799257151) (78334775100878151250) := rfl
  have hBridge5 : q11EdgeS001G027082Y = N3.frac (7416473577500000) (62667820080702521) := rfl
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
  have hInt17 : 0 < (78334775100878151250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78334775100878151249 rfl
  have hInt18 : (0 : Int) * 78334775100878151250 ≤ (139009257341799257151 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139009257341799257151 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G027082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62667820080702521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62667820080702520 rfl
  have hInt22 : (0 : Int) * 62667820080702521 ≤ (7416473577500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7416473577500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G027082P03LogValue.lo = N3.frac (158265841695) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G027082P03LogValue.hi = N3.frac (633063366783) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158265841695 : Int) * (274877906944 : Int) = (158265841695 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.lo) = N3.frac (158265841695) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (633063366783 : Int) * (1099511627776 : Int) = (633063366783 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.hi) = N3.frac (633063366783) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G027082P03AtanValue.lo = N3.frac (206736288207) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G027082P03AtanValue.hi = N3.frac (826945152829) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158265841695 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116612065249 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.lo) - (1 : Rat)) = N3.frac (-116612065249) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21532499020658352671980257280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139009257341799257151 : Int) * (-116612065249 : Int) * (21532499020658352671980257280000 : Int) = (-16210156587356927269952141845599 : Int) * 78334775100878151250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.lo) - (1 : Rat))) = N3.frac (-16210156587356927269952141845599) (21532499020658352671980257280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269156237758229408399753216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (7416473577500000 : Int) * (206736288207 : Int) * (269156237758229408399753216 : Int) = (47914194343676260954453125 : Int) * 62667820080702521 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.lo) = N3.frac (47914194343676260954453125) (269156237758229408399753216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21532499020658352671980257280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269156237758229408399753216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21532499020658352671980257280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16210156587356927269952141845599 : Int) * 269156237758229408399753216 + (47914194343676260954453125 : Int) * 21532499020658352671980257280000) * (21532499020658352671980257280000 : Int) = (-12377021039862826393595891845599 : Int) * 21532499020658352671980257280000 * 269156237758229408399753216 := rfl
  have hBridge57 : ((q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.lo)) = N3.frac (-12377021039862826393595891845599) (21532499020658352671980257280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((633063366783 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-466448260993 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.hi) - (1 : Rat)) = N3.frac (-466448260993) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78334775100878151250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139009257341799257151 : Int) * (-466448260993 : Int) * (86129996082633410687921029120000 : Int) = (-64840626349010681307783169610943 : Int) * 78334775100878151250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.hi) - (1 : Rat))) = N3.frac (-64840626349010681307783169610943) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62667820080702521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (7416473577500000 : Int) * (826945152829 : Int) * (1076624951032917633599012864 : Int) = (191656777374936808617109375 : Int) * 62667820080702521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.hi) = N3.frac (191656777374936808617109375) (1076624951032917633599012864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076624951032917633599012864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86129996082633410687921029120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-64840626349010681307783169610943 : Int) * 1076624951032917633599012864 + (191656777374936808617109375 : Int) * 86129996082633410687921029120000) * (86129996082633410687921029120000 : Int) = (-49508084159015736618414419610943 : Int) * 86129996082633410687921029120000 * 1076624951032917633599012864 := rfl
  have hBridge77 : ((q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.hi)) = N3.frac (-49508084159015736618414419610943) (86129996082633410687921029120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21532499020658352671980257280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-632006463231 : Int) * 21532499020658352671980257280000 ≤ (-12377021039862826393595891845599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13880245622206371489238719922176 rfl
  have hInt80 : (-12377021039862826393595891845599 : Int) * 1099511627776 < ((-632006463231 : Int)+1) * 21532499020658352671980257280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7652253398451981182741537357823 rfl
  have hBridge81 : (rdn ((q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.lo))) = N3.frac (-632006463231) 1099511627776 := root129_rdn_cert (-632006463231 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86129996082633410687921029120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-632006463224 : Int)-1) * 86129996082633410687921029120000 < (-49508084159015736618414419610943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17654137779355559655199559647231 rfl
  have hInt84 : (-49508084159015736618414419610943 : Int) * 1099511627776 ≤ (-632006463224 : Int) * 86129996082633410687921029120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68475858303277851032721469472768 rfl
  have hBridge85 : (rup ((q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.hi))) = N3.frac (-632006463224) 1099511627776 := root129_rup_cert (-632006463224 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G027082P03.g.lo = N3.frac (-632006463231) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-632006463231 : Int) * 1099511627776 = (-632006463231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.lo))) = q11EdgeS001G027082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G027082P03.g.hi = N3.frac (-79000807903) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-632006463224 : Int) * 137438953472 = (-79000807903 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G027082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G027082Y * q11EdgeS001G027082P03AtanValue.hi))) = q11EdgeS001G027082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G027082P03.l.lo = N3.frac (158265841695) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158265841695 : Int) * 274877906944 = (158265841695 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.lo) = q11EdgeS001G027082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G027082P03.l.hi = N3.frac (633063366783) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (633063366783 : Int) * 1099511627776 = (633063366783 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G027082P03LogValue.hi) = q11EdgeS001G027082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G027082P03.a.lo = N3.frac (206736288207) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206736288207 : Int) * 137438953472 = (206736288207 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G027082P03AtanValue.lo = q11EdgeS001G027082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G027082P03.a.hi = N3.frac (826945152829) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (826945152829 : Int) * 549755813888 = (826945152829 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G027082P03AtanValue.hi = q11EdgeS001G027082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G027082P03_exact : edge (q11EdgeS001G027082X - pinnedEdge 3) q11EdgeS001G027082Y = q11EdgeS001G027082P03 := by
  rw [q11EdgeS001G027082P03U_exact]
  exact q11EdgeS001G027082P03AtU_exact

end Li2Lean.P0.Q11Data
end
