/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082F03U : Rat := ((1181959232277975901509 : Rat) / 200202768009426205000)
def q11EdgeS001G001082F03LogArgument : Rat := ((1397240293910788582529541163995741268477081 : Rat) / 40081148318636128665559733340702025000000)
def q11EdgeS001G001082F03AtanArgument : Rat := ((51389531838172865283 : Rat) / 634048330000000000)
theorem q11EdgeS001G001082F03U_exact : q11EdgeS001G001082X + frequencyEdge 3 = q11EdgeS001G001082F03U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 2 + (7 : Int) * 200202768009426205000) * (200202768009426205000 : Int) = (1181959232277975901509 : Int) * 200202768009426205000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G001082X + frequencyEdge 3) = N3.frac (1181959232277975901509) (200202768009426205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082F03U = N3.frac (1181959232277975901509) (200202768009426205000) := rfl
  have hInt9 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1181959232277975901509 : Int) * 200202768009426205000 = (1181959232277975901509 : Int) * 200202768009426205000 := rfl
  have hBridge12 : (q11EdgeS001G001082X + frequencyEdge 3) = q11EdgeS001G001082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082F03LogArgument_exact : q11EdgeS001G001082F03U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082F03LogArgument := by
  have hBridge1 : q11EdgeS001G001082F03U = N3.frac (1181959232277975901509) (200202768009426205000) := rfl
  have hInt2 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1181959232277975901509 : Int) * (1181959232277975901509 : Int) * (40081148318636128665559733340702025000000 : Int) = (1397027626767142190201441163995741268477081 : Int) * 200202768009426205000 * 200202768009426205000 := rfl
  have hBridge6 : (q11EdgeS001G001082F03U * q11EdgeS001G001082F03U) = N3.frac (1397027626767142190201441163995741268477081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03U ^ 2) = (q11EdgeS001G001082F03U * q11EdgeS001G001082F03U) := pow_two q11EdgeS001G001082F03U
  have hBridge8 : (q11EdgeS001G001082F03U ^ 2) = N3.frac (1397027626767142190201441163995741268477081) (40081148318636128665559733340702025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1397027626767142190201441163995741268477081 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 40081148318636128665559733340702025000000) * (40081148318636128665559733340702025000000 : Int) = (1397240293910788582529541163995741268477081 : Int) * 40081148318636128665559733340702025000000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082F03U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (1397240293910788582529541163995741268477081) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082F03LogArgument = N3.frac (1397240293910788582529541163995741268477081) (40081148318636128665559733340702025000000) := rfl
  have hInt23 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1397240293910788582529541163995741268477081 : Int) * 40081148318636128665559733340702025000000 = (1397240293910788582529541163995741268477081 : Int) * 40081148318636128665559733340702025000000 := rfl
  have hBridge26 : ((q11EdgeS001G001082F03U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082F03AtanArgument_exact : q11EdgeS001G001082F03U / q11EdgeS001G001082Y = q11EdgeS001G001082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G001082F03U = N3.frac (1181959232277975901509) (200202768009426205000) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (634048330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1181959232277975901509 : Int) * 40040553601885241 * (634048330000000000 : Int) = (51389531838172865283 : Int) * 200202768009426205000 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082F03U / q11EdgeS001G001082Y) = N3.frac (51389531838172865283) (634048330000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082F03AtanArgument = N3.frac (51389531838172865283) (634048330000000000) := rfl
  have hInt10 : (634048330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (634048330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51389531838172865283 : Int) * 634048330000000000 = (51389531838172865283 : Int) * 634048330000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082F03U / q11EdgeS001G001082Y) = q11EdgeS001G001082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082F03LogK : Int := 5
def q11EdgeS001G001082F03LogDown : Rat := ((1197790306663 : Rat) / 1099511627776)
def q11EdgeS001G001082F03LogUp : Rat := ((149723788333 : Rat) / 137438953472)
def q11EdgeS001G001082F03LogY : Rat := ((98278678887 : Rat) / 2297301934439)
theorem q11EdgeS001G001082F03LogK_exact : logRed q11EdgeS001G001082F03LogArgument = q11EdgeS001G001082F03LogK := by
  have hBridge1 : q11EdgeS001G001082F03LogArgument = N3.frac (1397240293910788582529541163995741268477081) (40081148318636128665559733340702025000000) := rfl
  have hInt2 : (40081148318636128665559733340702025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3330873604133401951419032701442007097321 : Int) * 1397240293910788582529541163995741268477081 + (-116115206496094930341403509909642581468361 : Int) * 40081148318636128665559733340702025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082F03LogArgument.num = (1397240293910788582529541163995741268477081 : Int) ∧ q11EdgeS001G001082F03LogArgument.den = (40081148318636128665559733340702025000000 : Nat) := N3.canonical hInt2 (3330873604133401951419032701442007097321) (-116115206496094930341403509909642581468361) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1397240293910788582529541163995741268477081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1397240293910788582529541163995741268477081 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1397240293910788582529541163995741268477081 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40081148318636128665559733340702025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40081148318636128665559733340702025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40081148318636128665559733340702025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2565193492392712234595822933804929600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1397240293910788582529541163995741268477081 : Int) * 1 * (2565193492392712234595822933804929600000000 : Int) = (1397240293910788582529541163995741268477081 : Int) * 40081148318636128665559733340702025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082F03LogArgument / pow2z (6 : Int)) = N3.frac (1397240293910788582529541163995741268477081) (2565193492392712234595822933804929600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2565193492392712234595822933804929600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2565193492392712234595822933804929599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1397240293910788582529541163995741268477081 : Int) * 3 ≤ (4 : Int) * 2565193492392712234595822933804929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6069053087838483190794668243232494594568757 rfl
  have hBridge42 : (q11EdgeS001G001082F03LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (2565193492392712234595822933804929600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2565193492392712234595822933804929599999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (1397240293910788582529541163995741268477081 : Int) * 3 < (2 : Int) * 2565193492392712234595822933804929600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938666103053058721603022375622635394568756 rfl
  have hBridge46 : (q11EdgeS001G001082F03LogArgument / pow2z (6 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G001082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082F03LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1397240293910788582529541163995741268477081 : Int) - (Nat.log2 40081148318636128665559733340702025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G001082F03LogArgument 6 he hBridge42 hBridge46
theorem q11EdgeS001G001082F03LogDown_exact : rdn (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK) = q11EdgeS001G001082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogArgument = N3.frac (1397240293910788582529541163995741268477081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282596746196356117297911466902464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1397240293910788582529541163995741268477081 : Int) * 1 * (1282596746196356117297911466902464800000000 : Int) = (1397240293910788582529541163995741268477081 : Int) * 40081148318636128665559733340702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK) = N3.frac (1397240293910788582529541163995741268477081) (1282596746196356117297911466902464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282596746196356117297911466902464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197790306663 : Int) * 1282596746196356117297911466902464800000000 ≤ (1397240293910788582529541163995741268477081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 568442753430145960827758932411404459001856 rfl
  have hInt18 : (1397240293910788582529541163995741268477081 : Int) * 1099511627776 < ((1197790306663 : Int)+1) * 1282596746196356117297911466902464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714153992766210156470152534491060340998143 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK)) = N3.frac (1197790306663) 1099511627776 := root129_rdn_cert (1197790306663 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F03LogDown = N3.frac (1197790306663) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197790306663 : Int) * 1099511627776 = (1197790306663 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK)) = q11EdgeS001G001082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F03LogUp_exact : rup (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK) = q11EdgeS001G001082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogArgument = N3.frac (1397240293910788582529541163995741268477081) (40081148318636128665559733340702025000000) := rfl
  have hInt10 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1282596746196356117297911466902464800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1397240293910788582529541163995741268477081 : Int) * 1 * (1282596746196356117297911466902464800000000 : Int) = (1397240293910788582529541163995741268477081 : Int) * 40081148318636128665559733340702025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK) = N3.frac (1397240293910788582529541163995741268477081) (1282596746196356117297911466902464800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1282596746196356117297911466902464800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197790306664 : Int)-1) * 1282596746196356117297911466902464800000000 < (1397240293910788582529541163995741268477081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 568442753430145960827758932411404459001855 rfl
  have hInt18 : (1397240293910788582529541163995741268477081 : Int) * 1099511627776 ≤ (1197790306664 : Int) * 1282596746196356117297911466902464800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714153992766210156470152534491060340998144 rfl
  have hBridge19 : (rup (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK)) = N3.frac (1197790306664) 1099511627776 := root129_rup_cert (1197790306664 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082F03LogUp = N3.frac (149723788333) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197790306664 : Int) * 137438953472 = (149723788333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082F03LogArgument / pow2z q11EdgeS001G001082F03LogK)) = q11EdgeS001G001082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082F03LogY_exact : logCoordinate q11EdgeS001G001082F03LogDown = q11EdgeS001G001082F03LogY := by
  have hBridge1 : q11EdgeS001G001082F03LogDown = N3.frac (1197790306663) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197790306663 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (98278678887 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082F03LogDown - (1 : Rat)) = N3.frac (98278678887) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197790306663 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2297301934439 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082F03LogDown + (1 : Rat)) = N3.frac (2297301934439) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98278678887 : Int) * 1099511627776 * (2297301934439 : Int) = (98278678887 : Int) * 1099511627776 * (2297301934439 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082F03LogDown - (1 : Rat)) / (q11EdgeS001G001082F03LogDown + (1 : Rat))) = N3.frac (98278678887) (2297301934439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082F03LogDown = ((q11EdgeS001G001082F03LogDown - (1 : Rat)) / (q11EdgeS001G001082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082F03LogDown = N3.frac (98278678887) (2297301934439) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt23 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98278678887 : Int) * 2297301934439 = (98278678887 : Int) * 2297301934439 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082F03LogDown = q11EdgeS001G001082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082F03LogH0 : Rat := ((1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732 : Rat) / 1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385)
def q11EdgeS001G001082F03LogH1 : Rat := ((299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489 : Rat) / 896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555)
def q11EdgeS001G001082F03LogH2 : Rat := ((11333586362219230747523061467840561369286926741815204580000333178945224024672 : Rat) / 56593844761182039234700466043762321432637248903011100338574479833877740683985)
def q11EdgeS001G001082F03LogH3 : Rat := ((306820005604918914130789808258865058478649582297175 : Rat) / 2144682649170542095410626907619156218747338840323757)
def q11EdgeS001G001082F03LogH4 : Rat := ((58140486246262852532720852 : Rat) / 522482021619739973970227379)
def q11EdgeS001G001082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F03LogP1 : Rat := ((9658698723774059558769 : Rat) / 5277596177977171454244721)
def q11EdgeS001G001082F03LogP2 : Rat := ((93290461036634646873215335704495658964795361 : Rat) / 27853021417799247992345803995053976866848556367841)
def q11EdgeS001G001082F03LogP3 : Rat := ((901064456954836693079254906976367714842058576794989399440038070609 : Rat) / 146996999379693608401819392321460575149707140007821039840453194373708417361)
def q11EdgeS001G001082F03LogP4 : Rat := ((8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321 : Rat) / 775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281)
def q11EdgeS001G001082F03LogP5 : Rat := ((84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849 : Rat) / 4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601)
def q11EdgeS001G001082F03LogP6 : Rat := ((811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881 : Rat) / 21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321)
theorem q11EdgeS001G001082F03LogH6_exact : hsum (q11EdgeS001G001082F03LogY ^ 2) 6 0 = q11EdgeS001G001082F03LogH6 := by
  have hBridge1 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt2 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge6 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge8 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082F03LogH5_exact : hsum (q11EdgeS001G001082F03LogY ^ 2) 5 1 = q11EdgeS001G001082F03LogH5 := by
  have hBridge1 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt2 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge6 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge8 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9658698723774059558769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5277596177977171454244721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH6)) = q11EdgeS001G001082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 5 0 q11EdgeS001G001082F03LogH6 q11EdgeS001G001082F03LogH5 q11EdgeS001G001082F03LogH6_exact hBridge32
theorem q11EdgeS001G001082F03LogH4_exact : hsum (q11EdgeS001G001082F03LogY ^ 2) 4 2 = q11EdgeS001G001082F03LogH4 := by
  have hBridge1 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt2 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge6 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge8 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogH4 = N3.frac (58140486246262852532720852) (522482021619739973970227379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58053557957748885996691931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9658698723774059558769 : Int) * (1 : Int) * (58053557957748885996691931 : Int) = (9658698723774059558769 : Int) * 5277596177977171454244721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH5) = N3.frac (9658698723774059558769) (58053557957748885996691931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58053557957748885996691931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522482021619739973970227379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58053557957748885996691931 + (9658698723774059558769 : Int) * 9) * (522482021619739973970227379 : Int) = (58140486246262852532720852 : Int) * 9 * 58053557957748885996691931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH5)) = N3.frac (58140486246262852532720852) (522482021619739973970227379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522482021619739973970227379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522482021619739973970227379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58140486246262852532720852 : Int) * 522482021619739973970227379 = (58140486246262852532720852 : Int) * 522482021619739973970227379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH5)) = q11EdgeS001G001082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 4 1 q11EdgeS001G001082F03LogH5 q11EdgeS001G001082F03LogH4 q11EdgeS001G001082F03LogH5_exact hBridge32
theorem q11EdgeS001G001082F03LogH3_exact : hsum (q11EdgeS001G001082F03LogY ^ 2) 3 3 = q11EdgeS001G001082F03LogH3 := by
  have hBridge1 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt2 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge6 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge8 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogH3 = N3.frac (306820005604918914130789808258865058478649582297175) (2144682649170542095410626907619156218747338840323757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F03LogH4 = N3.frac (58140486246262852532720852) (522482021619739973970227379) := rfl
  have hInt19 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522482021619739973970227379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306383235595791727915803843945593745535334120046251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9658698723774059558769 : Int) * (58140486246262852532720852 : Int) * (306383235595791727915803843945593745535334120046251 : Int) = (62395715589598030712280616181616134759351750132 : Int) * 5277596177977171454244721 * 522482021619739973970227379 := rfl
  have hBridge23 : ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH4) = N3.frac (62395715589598030712280616181616134759351750132) (306383235595791727915803843945593745535334120046251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306383235595791727915803843945593745535334120046251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2144682649170542095410626907619156218747338840323757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306383235595791727915803843945593745535334120046251 + (62395715589598030712280616181616134759351750132 : Int) * 7) * (2144682649170542095410626907619156218747338840323757 : Int) = (306820005604918914130789808258865058478649582297175 : Int) * 7 * 306383235595791727915803843945593745535334120046251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH4)) = N3.frac (306820005604918914130789808258865058478649582297175) (2144682649170542095410626907619156218747338840323757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2144682649170542095410626907619156218747338840323757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2144682649170542095410626907619156218747338840323757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306820005604918914130789808258865058478649582297175 : Int) * 2144682649170542095410626907619156218747338840323757 = (306820005604918914130789808258865058478649582297175 : Int) * 2144682649170542095410626907619156218747338840323757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH4)) = q11EdgeS001G001082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 3 2 q11EdgeS001G001082F03LogH4 q11EdgeS001G001082F03LogH3 q11EdgeS001G001082F03LogH4_exact hBridge32
theorem q11EdgeS001G001082F03LogH2_exact : hsum (q11EdgeS001G001082F03LogY ^ 2) 2 4 = q11EdgeS001G001082F03LogH2 := by
  have hBridge1 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt2 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge6 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge8 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogH2 = N3.frac (11333586362219230747523061467840561369286926741815204580000333178945224024672) (56593844761182039234700466043762321432637248903011100338574479833877740683985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F03LogH3 = N3.frac (306820005604918914130789808258865058478649582297175) (2144682649170542095410626907619156218747338840323757) := rfl
  have hInt19 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2144682649170542095410626907619156218747338840323757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11318768952236407846940093208752464286527449780602220067714895966775548136797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9658698723774059558769 : Int) * (306820005604918914130789808258865058478649582297175 : Int) * (11318768952236407846940093208752464286527449780602220067714895966775548136797 : Int) = (2963481996564580116593651817619416551895392242596902457087442433935177575 : Int) * 5277596177977171454244721 * 2144682649170542095410626907619156218747338840323757 := rfl
  have hBridge23 : ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH3) = N3.frac (2963481996564580116593651817619416551895392242596902457087442433935177575) (11318768952236407846940093208752464286527449780602220067714895966775548136797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11318768952236407846940093208752464286527449780602220067714895966775548136797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56593844761182039234700466043762321432637248903011100338574479833877740683985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11318768952236407846940093208752464286527449780602220067714895966775548136797 + (2963481996564580116593651817619416551895392242596902457087442433935177575 : Int) * 5) * (56593844761182039234700466043762321432637248903011100338574479833877740683985 : Int) = (11333586362219230747523061467840561369286926741815204580000333178945224024672 : Int) * 5 * 11318768952236407846940093208752464286527449780602220067714895966775548136797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH3)) = N3.frac (11333586362219230747523061467840561369286926741815204580000333178945224024672) (56593844761182039234700466043762321432637248903011100338574479833877740683985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56593844761182039234700466043762321432637248903011100338574479833877740683985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56593844761182039234700466043762321432637248903011100338574479833877740683985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11333586362219230747523061467840561369286926741815204580000333178945224024672 : Int) * 56593844761182039234700466043762321432637248903011100338574479833877740683985 = (11333586362219230747523061467840561369286926741815204580000333178945224024672 : Int) * 56593844761182039234700466043762321432637248903011100338574479833877740683985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH3)) = q11EdgeS001G001082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 2 3 q11EdgeS001G001082F03LogH3 q11EdgeS001G001082F03LogH2 q11EdgeS001G001082F03LogH3_exact hBridge32
theorem q11EdgeS001G001082F03LogH1_exact : hsum (q11EdgeS001G001082F03LogY ^ 2) 1 5 = q11EdgeS001G001082F03LogH1 := by
  have hBridge1 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt2 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge6 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge8 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogH1 = N3.frac (299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489) (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F03LogH2 = N3.frac (11333586362219230747523061467840561369286926741815204580000333178945224024672) (56593844761182039234700466043762321432637248903011100338574479833877740683985) := rfl
  have hInt19 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56593844761182039234700466043762321432637248903011100338574479833877740683985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298679458808647697852703423654136873771547495853769889563855762485815255551716876727175971542115493185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9658698723774059558769 : Int) * (11333586362219230747523061467840561369286926741815204580000333178945224024672 : Int) * (298679458808647697852703423654136873771547495853769889563855762485815255551716876727175971542115493185 : Int) = (109467696132549970325953102776556434664583501158516572160762473454383291636415698123213466689948768 : Int) * 5277596177977171454244721 * 56593844761182039234700466043762321432637248903011100338574479833877740683985 := rfl
  have hBridge23 : ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH2) = N3.frac (109467696132549970325953102776556434664583501158516572160762473454383291636415698123213466689948768) (298679458808647697852703423654136873771547495853769889563855762485815255551716876727175971542115493185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298679458808647697852703423654136873771547495853769889563855762485815255551716876727175971542115493185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 298679458808647697852703423654136873771547495853769889563855762485815255551716876727175971542115493185 + (109467696132549970325953102776556434664583501158516572160762473454383291636415698123213466689948768 : Int) * 3) * (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 : Int) = (299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489 : Int) * 3 * 298679458808647697852703423654136873771547495853769889563855762485815255551716876727175971542115493185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH2)) = N3.frac (299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489) (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489 : Int) * 896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 = (299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489 : Int) * 896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH2)) = q11EdgeS001G001082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 1 4 q11EdgeS001G001082F03LogH2 q11EdgeS001G001082F03LogH1 q11EdgeS001G001082F03LogH2_exact hBridge32
theorem q11EdgeS001G001082F03LogH0_exact : hsum (q11EdgeS001G001082F03LogY ^ 2) 0 6 = q11EdgeS001G001082F03LogH0 := by
  have hBridge1 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt2 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge6 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge8 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082F03LogH0 = N3.frac (1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732) (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082F03LogH1 = N3.frac (299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489) (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555) := rfl
  have hInt19 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9658698723774059558769 : Int) * (299007861897045347763681282962466543075541246357245439280338049906178405426626123821545611942185339489 : Int) * (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) = (962675618034467383855549440907772183769008472748511038521908298304230562037289456901710898187291148275767284523158603976347 : Int) * 5277596177977171454244721 * 896038376425943093558110270962410621314642487561309668691567287457445766655150630181527914626346479555 := rfl
  have hBridge23 : ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH1) = N3.frac (962675618034467383855549440907772183769008472748511038521908298304230562037289456901710898187291148275767284523158603976347) (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 + (962675618034467383855549440907772183769008472748511038521908298304230562037289456901710898187291148275767284523158603976347 : Int) * 1) * (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) = (1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732 : Int) * 1 * 1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH1)) = N3.frac (1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732) (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732 : Int) * 1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 = (1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732 : Int) * 1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082F03LogY ^ 2) * q11EdgeS001G001082F03LogH1)) = q11EdgeS001G001082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 0 5 q11EdgeS001G001082F03LogH1 q11EdgeS001G001082F03LogH0 q11EdgeS001G001082F03LogH1_exact hBridge32
theorem q11EdgeS001G001082F03LogP0_exact : (q11EdgeS001G001082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F03LogP0 := by
  have hBridge1 : q11EdgeS001G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082F03LogP1_exact : (q11EdgeS001G001082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F03LogP1 := by
  have hBridge1 : q11EdgeS001G001082F03LogP1 = N3.frac (9658698723774059558769) (5277596177977171454244721) := rfl
  have hBridge2 : q11EdgeS001G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt4 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge8 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge10 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9658698723774059558769 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 1 * 5277596177977171454244721 := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogP0 * (q11EdgeS001G001082F03LogY ^ 2)) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9658698723774059558769 : Int) * 5277596177977171454244721 = (9658698723774059558769 : Int) * 5277596177977171454244721 := rfl
  have hBridge19 : (q11EdgeS001G001082F03LogP0 * (q11EdgeS001G001082F03LogY ^ 2)) = q11EdgeS001G001082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 0 q11EdgeS001G001082F03LogP0 q11EdgeS001G001082F03LogP1 q11EdgeS001G001082F03LogP0_exact hBridge19
theorem q11EdgeS001G001082F03LogP2_exact : (q11EdgeS001G001082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F03LogP2 := by
  have hBridge1 : q11EdgeS001G001082F03LogP2 = N3.frac (93290461036634646873215335704495658964795361) (27853021417799247992345803995053976866848556367841) := rfl
  have hBridge2 : q11EdgeS001G001082F03LogP1 = N3.frac (9658698723774059558769) (5277596177977171454244721) := rfl
  have hBridge3 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt4 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge8 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge10 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge9.trans hBridge8
  have hInt11 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27853021417799247992345803995053976866848556367841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9658698723774059558769 : Int) * (9658698723774059558769 : Int) * (27853021417799247992345803995053976866848556367841 : Int) = (93290461036634646873215335704495658964795361 : Int) * 5277596177977171454244721 * 5277596177977171454244721 := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogP1 * (q11EdgeS001G001082F03LogY ^ 2)) = N3.frac (93290461036634646873215335704495658964795361) (27853021417799247992345803995053976866848556367841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27853021417799247992345803995053976866848556367841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27853021417799247992345803995053976866848556367841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93290461036634646873215335704495658964795361 : Int) * 27853021417799247992345803995053976866848556367841 = (93290461036634646873215335704495658964795361 : Int) * 27853021417799247992345803995053976866848556367841 := rfl
  have hBridge19 : (q11EdgeS001G001082F03LogP1 * (q11EdgeS001G001082F03LogY ^ 2)) = q11EdgeS001G001082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 1 q11EdgeS001G001082F03LogP1 q11EdgeS001G001082F03LogP2 q11EdgeS001G001082F03LogP1_exact hBridge19
theorem q11EdgeS001G001082F03LogP3_exact : (q11EdgeS001G001082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F03LogP3 := by
  have hBridge1 : q11EdgeS001G001082F03LogP3 = N3.frac (901064456954836693079254906976367714842058576794989399440038070609) (146996999379693608401819392321460575149707140007821039840453194373708417361) := rfl
  have hBridge2 : q11EdgeS001G001082F03LogP2 = N3.frac (93290461036634646873215335704495658964795361) (27853021417799247992345803995053976866848556367841) := rfl
  have hBridge3 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt4 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge8 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge10 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge9.trans hBridge8
  have hInt11 : (27853021417799247992345803995053976866848556367841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146996999379693608401819392321460575149707140007821039840453194373708417361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93290461036634646873215335704495658964795361 : Int) * (9658698723774059558769 : Int) * (146996999379693608401819392321460575149707140007821039840453194373708417361 : Int) = (901064456954836693079254906976367714842058576794989399440038070609 : Int) * 27853021417799247992345803995053976866848556367841 * 5277596177977171454244721 := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogP2 * (q11EdgeS001G001082F03LogY ^ 2)) = N3.frac (901064456954836693079254906976367714842058576794989399440038070609) (146996999379693608401819392321460575149707140007821039840453194373708417361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146996999379693608401819392321460575149707140007821039840453194373708417361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146996999379693608401819392321460575149707140007821039840453194373708417361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (901064456954836693079254906976367714842058576794989399440038070609 : Int) * 146996999379693608401819392321460575149707140007821039840453194373708417361 = (901064456954836693079254906976367714842058576794989399440038070609 : Int) * 146996999379693608401819392321460575149707140007821039840453194373708417361 := rfl
  have hBridge19 : (q11EdgeS001G001082F03LogP2 * (q11EdgeS001G001082F03LogY ^ 2)) = q11EdgeS001G001082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 2 q11EdgeS001G001082F03LogP2 q11EdgeS001G001082F03LogP3 q11EdgeS001G001082F03LogP2_exact hBridge19
theorem q11EdgeS001G001082F03LogP4_exact : (q11EdgeS001G001082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F03LogP4 := by
  have hBridge1 : q11EdgeS001G001082F03LogP4 = N3.frac (8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321) (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281) := rfl
  have hBridge2 : q11EdgeS001G001082F03LogP3 = N3.frac (901064456954836693079254906976367714842058576794989399440038070609) (146996999379693608401819392321460575149707140007821039840453194373708417361) := rfl
  have hBridge3 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt4 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge8 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge10 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge9.trans hBridge8
  have hInt11 : (146996999379693608401819392321460575149707140007821039840453194373708417361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (901064456954836693079254906976367714842058576794989399440038070609 : Int) * (9658698723774059558769 : Int) * (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 : Int) = (8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321 : Int) * 146996999379693608401819392321460575149707140007821039840453194373708417361 * 5277596177977171454244721 := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogP3 * (q11EdgeS001G001082F03LogY ^ 2)) = N3.frac (8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321) (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321 : Int) * 775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 = (8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321 : Int) * 775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 := rfl
  have hBridge19 : (q11EdgeS001G001082F03LogP3 * (q11EdgeS001G001082F03LogY ^ 2)) = q11EdgeS001G001082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 3 q11EdgeS001G001082F03LogP3 q11EdgeS001G001082F03LogP4 q11EdgeS001G001082F03LogP3_exact hBridge19
theorem q11EdgeS001G001082F03LogP5_exact : (q11EdgeS001G001082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F03LogP5 := by
  have hBridge1 : q11EdgeS001G001082F03LogP5 = N3.frac (84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849) (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601) := rfl
  have hBridge2 : q11EdgeS001G001082F03LogP4 = N3.frac (8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321) (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281) := rfl
  have hBridge3 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt4 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge8 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge10 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge9.trans hBridge8
  have hInt11 : (775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8703110120427847192091031791809505767764824655641902219647614224363120296915164607120321 : Int) * (9658698723774059558769 : Int) * (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 : Int) = (84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849 : Int) * 775790802100383630786242658841913957848175313905895817048976006456663001433030848642015510499001281 * 5277596177977171454244721 := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogP4 * (q11EdgeS001G001082F03LogY ^ 2)) = N3.frac (84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849) (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849 : Int) * 4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 = (84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849 : Int) * 4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 := rfl
  have hBridge19 : (q11EdgeS001G001082F03LogP4 * (q11EdgeS001G001082F03LogY ^ 2)) = q11EdgeS001G001082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 4 q11EdgeS001G001082F03LogP4 q11EdgeS001G001082F03LogP5 q11EdgeS001G001082F03LogP4_exact hBridge19
theorem q11EdgeS001G001082F03LogP6_exact : (q11EdgeS001G001082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F03LogP6 := by
  have hBridge1 : q11EdgeS001G001082F03LogP6 = N3.frac (811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881) (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321) := rfl
  have hBridge2 : q11EdgeS001G001082F03LogP5 = N3.frac (84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849) (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601) := rfl
  have hBridge3 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hInt4 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge8 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge10 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge9.trans hBridge8
  have hInt11 : (4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84060718613041549467625182318313414873621263968463356470506100217460979489283926297194061737662643908953644849 : Int) * (9658698723774059558769 : Int) * (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 : Int) = (811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881 : Int) * 4094310572074828846348964187832400235949488291143378910232861139153042576224722358690566564152297487119086762047458666487601 * 5277596177977171454244721 := rfl
  have hBridge15 : (q11EdgeS001G001082F03LogP5 * (q11EdgeS001G001082F03LogY ^ 2)) = N3.frac (811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881) (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881 : Int) * 21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 = (811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881 : Int) * 21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 := rfl
  have hBridge19 : (q11EdgeS001G001082F03LogP5 * (q11EdgeS001G001082F03LogY ^ 2)) = q11EdgeS001G001082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03LogY ^ 2) 5 q11EdgeS001G001082F03LogP5 q11EdgeS001G001082F03LogP6 q11EdgeS001G001082F03LogP5_exact hBridge19
def q11EdgeS001G001082F03LogPositive : QI := ⟨((3904748689141 : Rat) / 1099511627776), ((3904748689143 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082F03LogPositive_exact : logPos q11EdgeS001G001082F03LogArgument q11EdgeS001G001082F03LogK = q11EdgeS001G001082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082F03LogArgument q11EdgeS001G001082F03LogK q11EdgeS001G001082F03LogDown q11EdgeS001G001082F03LogUp q11EdgeS001G001082F03LogY q11EdgeS001G001082F03LogH0 q11EdgeS001G001082F03LogP6 q11EdgeS001G001082F03LogPositive
    q11EdgeS001G001082F03LogDown_exact q11EdgeS001G001082F03LogUp_exact q11EdgeS001G001082F03LogY_exact q11EdgeS001G001082F03LogH0_exact q11EdgeS001G001082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F03LogDown = N3.frac (1197790306663) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F03LogUp = N3.frac (149723788333) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G001082F03LogY = N3.frac (98278678887) (2297301934439) := rfl
  have hBridge7 : q11EdgeS001G001082F03LogH0 = N3.frac (1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732) (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385) := rfl
  have hBridge8 : q11EdgeS001G001082F03LogP6 = N3.frac (811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881) (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197790306663 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197790306662 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2297301934439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2297301934438 rfl
  have hInt15 : (0 : Int) * 2297301934439 ≤ (98278678887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 98278678887 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G001082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98278678887 : Int) * (1577272245866843573228206761756381863024322000562949391478173446872225622408555397552769838096821823689124170672794745201702732 : Int) * (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 : Int) = (155012232568924832493554602309497565239118160564215536474715462454445416463704127437639292555736531225597164083821777510539126843858619284 : Int) * 2297301934439 * 1576309570248809105844351212315474090840552992090200880439651538573921391846518108095868127198634532540848403388271586597726385 := rfl
  have hBridge21 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0) = N3.frac (155012232568924832493554602309497565239118160564215536474715462454445416463704127437639292555736531225597164083821777510539126843858619284) (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (155012232568924832493554602309497565239118160564215536474715462454445416463704127437639292555736531225597164083821777510539126843858619284 : Int) * (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 : Int) = (310024465137849664987109204618995130478236321128431072949430924908890832927408254875278585111473062451194328167643555021078253687717238568 : Int) * 1 * 3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) = N3.frac (310024465137849664987109204618995130478236321128431072949430924908890832927408254875278585111473062451194328167643555021078253687717238568) (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49640370882711308713514470247354215481554389138845060813407294306281046260598648633498185125292612817698534236044734523419717480937825888543723650826290220510919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98278678887 : Int) * (811917155587314747748308685730509995229201771103171850898615880974605097991926591844084077542115291119636389342770451567291269630881 : Int) * (49640370882711308713514470247354215481554389138845060813407294306281046260598648633498185125292612817698534236044734523419717480937825888543723650826290220510919 : Int) = (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447 : Int) * 2297301934439 * 21608117826633643093264509883710869518906397882327796857661719744048041746419196766679846335218451209703997992187595226587818289132983274463366204321 := rfl
  have hBridge31 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) = N3.frac (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447) (49640370882711308713514470247354215481554389138845060813407294306281046260598648633498185125292612817698534236044734523419717480937825888543723650826290220510919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2297301934439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (98278678887 : Int) * (98278678887 : Int) * (5277596177977171454244721 : Int) = (9658698723774059558769 : Int) * 2297301934439 * 2297301934439 := rfl
  have hBridge36 : (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) = N3.frac (9658698723774059558769) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G001082F03LogY ^ 2) = (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogY) := pow_two q11EdgeS001G001082F03LogY
  have hBridge38 : (q11EdgeS001G001082F03LogY ^ 2) = N3.frac (9658698723774059558769) (5277596177977171454244721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5277596177977171454244721 - (9658698723774059558769 : Int) * 1) * (5277596177977171454244721 : Int) = (5267937479253397394685952 : Int) * 1 * 5277596177977171454244721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2)) = N3.frac (5267937479253397394685952) (5277596177977171454244721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49640370882711308713514470247354215481554389138845060813407294306281046260598648633498185125292612817698534236044734523419717480937825888543723650826290220510919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5277596177977171454244721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49549522441352105379327152217256666366990744208988268515413444858341310927792636405878065632345933471666634933375299637070759776660900792221149370573522078793728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5267937479253397394685952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447 : Int) * 5277596177977171454244721 * (49549522441352105379327152217256666366990744208988268515413444858341310927792636405878065632345933471666634933375299637070759776660900792221149370573522078793728 : Int) = (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447 : Int) * 49640370882711308713514470247354215481554389138845060813407294306281046260598648633498185125292612817698534236044734523419717480937825888543723650826290220510919 * (5267937479253397394685952 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))) = N3.frac (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447) (49549522441352105379327152217256666366990744208988268515413444858341310927792636405878065632345933471666634933375299637070759776660900792221149370573522078793728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49549522441352105379327152217256666366990744208988268515413444858341310927792636405878065632345933471666634933375299637070759776660900792221149370573522078793728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447 : Int) * (24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 : Int) = (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447 : Int) * 1 * 49549522441352105379327152217256666366990744208988268515413444858341310927792636405878065632345933471666634933375299637070759776660900792221149370573522078793728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2)))) = N3.frac (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447) (24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G001082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G001082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G001082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G001082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((149723788333 : Int) * 1099511627776 - (1197790306663 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G001082F03LogUp - q11EdgeS001G001082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197790306663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197790306663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197790306663 : Int) = (1 : Int) * 1099511627776 * (1197790306663 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G001082F03LogUp - q11EdgeS001G001082F03LogDown) / q11EdgeS001G001082F03LogDown) = N3.frac (1) (1197790306663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((310024465137849664987109204618995130478236321128431072949430924908890832927408254875278585111473062451194328167643555021078253687717238568 : Int) * 24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 - (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447 : Int) * 3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015) * (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) = (816594749692583240983265758857346832249107271419323340093464698978523658869908614005627922866299652408902782058040559692542093434917158662039543429825058615961273 : Int) * 3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 * 24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) = N3.frac (816594749692583240983265758857346832249107271419323340093464698978523658869908614005627922866299652408902782058040559692542093434917158662039543429825058615961273) (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G001082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((816594749692583240983265758857346832249107271419323340093464698978523658869908614005627922866299652408902782058040559692542093434917158662039543429825058615961273 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640) * (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 : Int) = (646090790487684679511128261717372173082146908204345463019731864630859364123988812365021646234696526523083998501457481298821015472082652305623131136835534889220393253192897102613 : Int) * 9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) + ((q11EdgeS001G001082F03LogK : Rat) * L2.lo)) = N3.frac (646090790487684679511128261717372173082146908204345463019731864630859364123988812365021646234696526523083998501457481298821015472082652305623131136835534889220393253192897102613) (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((310024465137849664987109204618995130478236321128431072949430924908890832927408254875278585111473062451194328167643555021078253687717238568 : Int) * 24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 + (79794145416812123984555435622261790839874622827580302081642512559061827027181722038321052227391156914679267408418246184533804560451888817909447 : Int) * 3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015) * (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) = (816594749692583302424757729802682300356792700560902286796924276215356261734643284483234733796225621916112997149231383995577997916966720753069054977779448406235463 : Int) * 3621259025007297921392265940493253429221387200237307948610112436364952240886929371915280355476467221605477530890120917895656530779730473015 * 24774761220676052689663576108628333183495372104494134257706722429170655463896318202939032816172966735833317466687649818535379888330450396110574685286761039396864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) = N3.frac (816594749692583302424757729802682300356792700560902286796924276215356261734643284483234733796225621916112997149231383995577997916966720753069054977779448406235463) (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197790306663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((816594749692583302424757729802682300356792700560902286796924276215356261734643284483234733796225621916112997149231383995577997916966720753069054977779448406235463 : Int) * 1197790306663 + (1 : Int) * 9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640) * (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) = (816594749700546535235126339458341083589690341821520889686535663647477237898007304192782906947579452320947649931010077427711578262232561874424707975561994591164743 : Int) * 9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 * 1197790306663 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) + ((q11EdgeS001G001082F03LogUp - q11EdgeS001G001082F03LogDown) / q11EdgeS001G001082F03LogDown)) = N3.frac (816594749700546535235126339458341083589690341821520889686535663647477237898007304192782906947579452320947649931010077427711578262232561874424707975561994591164743) (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G001082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((816594749700546535235126339458341083589690341821520889686535663647477237898007304192782906947579452320947649931010077427711578262232561874424707975561994591164743 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640) * (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 : Int) = (646090790487836567296077602460452229325436578279024019289783812338419041009101272136431796683481930965922715123697595104623334444683381849558254024080199138406266785853896686827 : Int) * 9538283069960280285520476801821908275645718260230241689217088135230702353600082508131527634226592193295827224674745180136121257007223402502571253835403000167792640 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) + ((q11EdgeS001G001082F03LogUp - q11EdgeS001G001082F03LogDown) / q11EdgeS001G001082F03LogDown)) + ((q11EdgeS001G001082F03LogK : Rat) * L2.hi)) = N3.frac (646090790487836567296077602460452229325436578279024019289783812338419041009101272136431796683481930965922715123697595104623334444683381849558254024080199138406266785853896686827) (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904748689141 : Int) * 181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 ≤ (646090790487684679511128261717372173082146908204345463019731864630859364123988812365021646234696526523083998501457481298821015472082652305623131136835534889220393253192897102613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23464023750737516792073337255322855076307693025197150607977088601944652041943694882387821128805913346097537223868273528358725728606734544474545966718151148170402615293732978688 rfl
  have hInt114 : (646090790487684679511128261717372173082146908204345463019731864630859364123988812365021646234696526523083998501457481298821015472082652305623131136835534889220393253192897102613 : Int) * 1099511627776 < ((3904748689141 : Int)+1) * 181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 158464287977936042120594448423958537510318708117500025165969447180501300442188738210330830341885618661040280629577641314935823393387730377525790753470046944629597384706267021311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) + ((q11EdgeS001G001082F03LogK : Rat) * L2.lo))) = N3.frac (3904748689141) 1099511627776 := root129_rdn_cert (3904748689141 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904748689143 : Int)-1) * 181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 < (646090790487836567296077602460452229325436578279024019289783812338419041009101272136431796683481930965922715123697595104623334444683381849558254024080199138406266785853896686827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8538097691004632001435599517098083385496176328928038852202505430100683640302648662766130714214040892975733511620445924860261583853343915447905439482643735941556245688066506751 rfl
  have hInt118 : (646090790487836567296077602460452229325436578279024019289783812338419041009101272136431796683481930965922715123697595104623334444683381849558254024080199138406266785853896686827 : Int) * 1099511627776 ≤ (3904748689143 : Int) * 181928311728673558912667785679281392586626401142697175773946535782445952484132433092718651470691532007137817853445914843294549121994464922000336720188198092800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173390214037668926911232186162183309201130224813769136921744030352345268843829784429952520756477491114162084341825468918434287538141121006552431280705554356858443754311933493248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) + ((q11EdgeS001G001082F03LogUp - q11EdgeS001G001082F03LogDown) / q11EdgeS001G001082F03LogDown)) + ((q11EdgeS001G001082F03LogK : Rat) * L2.hi))) = N3.frac (3904748689143) 1099511627776 := root129_rup_cert (3904748689143 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G001082F03LogPositive.lo = N3.frac (3904748689141) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G001082F03LogPositive.hi = N3.frac (3904748689143) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904748689141 : Int) * 1099511627776 = (3904748689141 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) + ((q11EdgeS001G001082F03LogK : Rat) * L2.lo))) = q11EdgeS001G001082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904748689143 : Int) * 1099511627776 = (3904748689143 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082F03LogY * q11EdgeS001G001082F03LogP6) / ((1 : Rat) - (q11EdgeS001G001082F03LogY ^ 2))))) + ((q11EdgeS001G001082F03LogUp - q11EdgeS001G001082F03LogDown) / q11EdgeS001G001082F03LogDown)) + ((q11EdgeS001G001082F03LogK : Rat) * L2.hi))) = q11EdgeS001G001082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G001082F03LogValue : QI := ⟨((3904748689141 : Rat) / 1099511627776), ((3904748689143 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G001082F03LogValue_exact : logI q11EdgeS001G001082F03LogArgument = q11EdgeS001G001082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082F03LogArgument q11EdgeS001G001082F03LogK q11EdgeS001G001082F03LogPositive q11EdgeS001G001082F03LogValue q11EdgeS001G001082F03LogK_exact q11EdgeS001G001082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F03LogArgument = N3.frac (1397240293910788582529541163995741268477081) (40081148318636128665559733340702025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt7 : (0 : Int) * 40081148318636128665559733340702025000000 < (1397240293910788582529541163995741268477081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1397240293910788582529541163995741268477080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F03LogPositive.lo = N3.frac (3904748689141) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082F03LogPositive.hi = N3.frac (3904748689143) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G001082F03LogValue.lo = N3.frac (3904748689141) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082F03LogValue.hi = N3.frac (3904748689143) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3904748689141 : Int) * 1099511627776 = (3904748689141 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082F03LogPositive.lo = q11EdgeS001G001082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3904748689143 : Int) * 1099511627776 = (3904748689143 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G001082F03LogPositive.hi = q11EdgeS001G001082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082F03AtanMagnitude : Rat := ((51389531838172865283 : Rat) / 634048330000000000)
def q11EdgeS001G001082F03AtanReduced : Rat := ((634048330000000000 : Rat) / 51389531838172865283)
def q11EdgeS001G001082F03AtanRatio : Rat := ((634048330000000000 : Rat) / 51389531838172865283)
def q11EdgeS001G001082F03AtanDown : Rat := ((13565866169 : Rat) / 1099511627776)
def q11EdgeS001G001082F03AtanUp : Rat := ((6782933085 : Rat) / 549755813888)
def q11EdgeS001G001082F03AtanIndex : Nat := 0
theorem q11EdgeS001G001082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082F03AtanArgument = q11EdgeS001G001082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082F03AtanArgument = N3.frac (51389531838172865283) (634048330000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (634048330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634048329999999999 rfl
  have hInt5 : (0 : Int) * 634048330000000000 ≤ (51389531838172865283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51389531838172865283 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082F03AtanMagnitude = N3.frac (51389531838172865283) (634048330000000000) := rfl
  have hInt8 : (634048330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (634048330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51389531838172865283 : Int) * 634048330000000000 = (51389531838172865283 : Int) * 634048330000000000 := rfl
  have hBridge11 : q11EdgeS001G001082F03AtanArgument = q11EdgeS001G001082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082F03AtanMagnitude = q11EdgeS001G001082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G001082F03AtanMagnitude = N3.frac (51389531838172865283) (634048330000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (634048330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634048329999999999 rfl
  have hInt5 : (1 : Int) * 634048330000000000 < (51389531838172865283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50755483508172865282 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (634048330000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 634048330000000000 * (51389531838172865283 : Int) = (634048330000000000 : Int) * 1 * (51389531838172865283 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082F03AtanMagnitude) = N3.frac (634048330000000000) (51389531838172865283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082F03AtanReduced = N3.frac (634048330000000000) (51389531838172865283) := rfl
  have hInt14 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (634048330000000000 : Int) * 51389531838172865283 = (634048330000000000 : Int) * 51389531838172865283 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082F03AtanMagnitude) = q11EdgeS001G001082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082F03AtanIndex_exact : atIdx q11EdgeS001G001082F03AtanReduced = q11EdgeS001G001082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G001082F03AtanReduced = N3.frac (634048330000000000) (51389531838172865283) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (51389531838172865283 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51389531838172865282 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (634048330000000000 : Int) * 8 < (1 : Int) * 51389531838172865283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46317145198172865282 rfl
  have hBridge13 : q11EdgeS001G001082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082F03AtanIndex]
theorem q11EdgeS001G001082F03AtanRatio_exact : (q11EdgeS001G001082F03AtanReduced - (q11EdgeS001G001082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082F03AtanReduced * ((q11EdgeS001G001082F03AtanIndex : Rat) / 4)) = q11EdgeS001G001082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G001082F03AtanReduced = N3.frac (634048330000000000) (51389531838172865283) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((634048330000000000 : Int) * 1 - (0 : Int) * 51389531838172865283) * (51389531838172865283 : Int) = (634048330000000000 : Int) * 51389531838172865283 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082F03AtanReduced - ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (634048330000000000) (51389531838172865283) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (634048330000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 51389531838172865283 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082F03AtanReduced * ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082F03AtanReduced * ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (634048330000000000 : Int) * 1 * (51389531838172865283 : Int) = (634048330000000000 : Int) * 51389531838172865283 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F03AtanReduced - ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F03AtanReduced * ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (634048330000000000) (51389531838172865283) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082F03AtanRatio = N3.frac (634048330000000000) (51389531838172865283) := rfl
  have hInt35 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (51389531838172865283 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (634048330000000000 : Int) * 51389531838172865283 = (634048330000000000 : Int) * 51389531838172865283 := rfl
  have hBridge38 : ((q11EdgeS001G001082F03AtanReduced - ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082F03AtanReduced * ((q11EdgeS001G001082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082F03AtanDown_exact : rdn q11EdgeS001G001082F03AtanRatio = q11EdgeS001G001082F03AtanDown := by
  have hBridge1 : q11EdgeS001G001082F03AtanRatio = N3.frac (634048330000000000) (51389531838172865283) := rfl
  have hInt2 : 0 < (51389531838172865283 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13565866169 : Int) * 51389531838172865283 ≤ (634048330000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2736758163555689173 rfl
  have hInt4 : (634048330000000000 : Int) * 1099511627776 < ((13565866169 : Int)+1) * 51389531838172865283 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48652773674617176109 rfl
  have hBridge5 : (rdn q11EdgeS001G001082F03AtanRatio) = N3.frac (13565866169) 1099511627776 := root129_rdn_cert (13565866169 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13565866169 : Int) * 1099511627776 = (13565866169 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082F03AtanRatio) = q11EdgeS001G001082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082F03AtanUp_exact : rup q11EdgeS001G001082F03AtanRatio = q11EdgeS001G001082F03AtanUp := by
  have hBridge1 : q11EdgeS001G001082F03AtanRatio = N3.frac (634048330000000000) (51389531838172865283) := rfl
  have hInt2 : 0 < (51389531838172865283 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13565866170 : Int)-1) * 51389531838172865283 < (634048330000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2736758163555689172 rfl
  have hInt4 : (634048330000000000 : Int) * 1099511627776 ≤ (13565866170 : Int) * 51389531838172865283 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48652773674617176110 rfl
  have hBridge5 : (rup q11EdgeS001G001082F03AtanRatio) = N3.frac (13565866170) 1099511627776 := root129_rup_cert (13565866170 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082F03AtanUp = N3.frac (6782933085) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13565866170 : Int) * 549755813888 = (6782933085 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082F03AtanRatio) = q11EdgeS001G001082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082F03AtanH0 : Rat := ((8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G001082F03AtanH1 : Rat := ((2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G001082F03AtanH2 : Rat := ((1224291894409129673044329761356841579953424106927254150037645158302128047893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G001082F03AtanH3 : Rat := ((144671533122160239385876685922765192384305237521375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G001082F03AtanH4 : Rat := ((13296527721236683953138887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G001082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082F03AtanP1 : Rat := ((184032724915218736561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G001082F03AtanP2 : Rat := ((33868043839720571127943780080313118106721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G001082F03AtanP3 : Rat := ((6232828395371864396292866662035002985056199400911565982526481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G001082F03AtanP4 : Rat := ((1147044393529234527022154466125265421252536485977921950152853230784116543545371841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G001082F03AtanP5 : Rat := ((211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G001082F03AtanP6 : Rat := ((38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G001082F03AtanH6_exact : hsum (-q11EdgeS001G001082F03AtanDown ^ 2) 6 0 = q11EdgeS001G001082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge8 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (-184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082F03AtanH5_exact : hsum (-q11EdgeS001G001082F03AtanDown ^ 2) 5 1 = q11EdgeS001G001082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge8 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (-184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-184032724915218736561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH6)) = q11EdgeS001G001082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F03AtanDown ^ 2) 5 0 q11EdgeS001G001082F03AtanH6 q11EdgeS001G001082F03AtanH5 q11EdgeS001G001082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_346ea97ced0fa66a : q11EdgeS001G001082F03AtanH4 = N3.frac (13296527721236683953138887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanH4_exact : hsum (-q11EdgeS001G001082F03AtanDown ^ 2) 4 2 = q11EdgeS001G001082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge8 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (-184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F03AtanH4 = N3.frac (13296527721236683953138887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_346ea97ced0fa66a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-184032724915218736561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-184032724915218736561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH5) = N3.frac (-184032724915218736561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-184032724915218736561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296527721236683953138887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH5)) = N3.frac (13296527721236683953138887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296527721236683953138887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296527721236683953138887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH5)) = q11EdgeS001G001082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F03AtanDown ^ 2) 4 1 q11EdgeS001G001082F03AtanH5 q11EdgeS001G001082F03AtanH4 q11EdgeS001G001082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_95e8680b2cd7e7e8 : q11EdgeS001G001082F03AtanH3 = N3.frac (144671533122160239385876685922765192384305237521375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanH3_exact : hsum (-q11EdgeS001G001082F03AtanDown ^ 2) 3 3 = q11EdgeS001G001082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge8 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (-184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F03AtanH3 = N3.frac (144671533122160239385876685922765192384305237521375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95e8680b2cd7e7e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F03AtanH4 = N3.frac (13296527721236683953138887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_346ea97ced0fa66a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-184032724915218736561 : Int) * (13296527721236683953138887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2446996228449930898301788020975223090297747607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH4) = N3.frac (-2446996228449930898301788020975223090297747607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2446996228449930898301788020975223090297747607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144671533122160239385876685922765192384305237521375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH4)) = N3.frac (144671533122160239385876685922765192384305237521375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144671533122160239385876685922765192384305237521375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144671533122160239385876685922765192384305237521375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH4)) = q11EdgeS001G001082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F03AtanDown ^ 2) 3 2 q11EdgeS001G001082F03AtanH4 q11EdgeS001G001082F03AtanH3 q11EdgeS001G001082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ad702d783d7b993f : q11EdgeS001G001082F03AtanH2 = N3.frac (1224291894409129673044329761356841579953424106927254150037645158302128047893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanH2_exact : hsum (-q11EdgeS001G001082F03AtanDown ^ 2) 2 4 = q11EdgeS001G001082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge8 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (-184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F03AtanH2 = N3.frac (1224291894409129673044329761356841579953424106927254150037645158302128047893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad702d783d7b993f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F03AtanH3 = N3.frac (144671533122160239385876685922765192384305237521375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_95e8680b2cd7e7e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-184032724915218736561 : Int) * (144671533122160239385876685922765192384305237521375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-26624296458133471379081331600190303004446721509957588125587838731491375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH3) = N3.frac (-26624296458133471379081331600190303004446721509957588125587838731491375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-26624296458133471379081331600190303004446721509957588125587838731491375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224291894409129673044329761356841579953424106927254150037645158302128047893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH3)) = N3.frac (1224291894409129673044329761356841579953424106927254150037645158302128047893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224291894409129673044329761356841579953424106927254150037645158302128047893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224291894409129673044329761356841579953424106927254150037645158302128047893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH3)) = q11EdgeS001G001082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F03AtanDown ^ 2) 2 3 q11EdgeS001G001082F03AtanH3 q11EdgeS001G001082F03AtanH2 q11EdgeS001G001082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_62c03025b1097cbc : q11EdgeS001G001082F03AtanH1 = N3.frac (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanH1_exact : hsum (-q11EdgeS001G001082F03AtanDown ^ 2) 1 5 = q11EdgeS001G001082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge8 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (-184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F03AtanH1 = N3.frac (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62c03025b1097cbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F03AtanH2 = N3.frac (1224291894409129673044329761356841579953424106927254150037645158302128047893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ad702d783d7b993f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184032724915218736561 : Int) * (1224291894409129673044329761356841579953424106927254150037645158302128047893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-225309773419727384982574257724015994729351623403493727439493852162149372019463722442272758115973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH2) = N3.frac (-225309773419727384982574257724015994729351623403493727439493852162149372019463722442272758115973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-225309773419727384982574257724015994729351623403493727439493852162149372019463722442272758115973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH2)) = N3.frac (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH2)) = q11EdgeS001G001082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F03AtanDown ^ 2) 1 4 q11EdgeS001G001082F03AtanH2 q11EdgeS001G001082F03AtanH1 q11EdgeS001G001082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1abc0189f4fa50a2 : q11EdgeS001G001082F03AtanH0 = N3.frac (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanH0_exact : hsum (-q11EdgeS001G001082F03AtanDown ^ 2) 0 6 = q11EdgeS001G001082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge8 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (-184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082F03AtanH0 = N3.frac (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1abc0189f4fa50a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082F03AtanH1 = N3.frac (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_62c03025b1097cbc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-184032724915218736561 : Int) * (2466839716715231417781267496368108676371394371698530455561393563182501633904620371554078937653629307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-453979234996190298935277944735787534319858220863718657401719665787820257686285114808494077841490079258857972188781993227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH1) = N3.frac (-453979234996190298935277944735787534319858220863718657401719665787820257686285114808494077841490079258857972188781993227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-453979234996190298935277944735787534319858220863718657401719665787820257686285114808494077841490079258857972188781993227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH1)) = N3.frac (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082F03AtanDown ^ 2)) * q11EdgeS001G001082F03AtanH1)) = q11EdgeS001G001082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082F03AtanDown ^ 2) 0 5 q11EdgeS001G001082F03AtanH1 q11EdgeS001G001082F03AtanH0 q11EdgeS001G001082F03AtanH1_exact hBridge33
theorem q11EdgeS001G001082F03AtanP0_exact : (q11EdgeS001G001082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cab8f18a9a55fb1b : q11EdgeS001G001082F03AtanP1 = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanP1_exact : (q11EdgeS001G001082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G001082F03AtanP1 = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cab8f18a9a55fb1b
  have hBridge2 : q11EdgeS001G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge10 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (184032724915218736561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03AtanP0 * (q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184032724915218736561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (184032724915218736561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F03AtanP0 * (q11EdgeS001G001082F03AtanDown ^ 2)) = q11EdgeS001G001082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03AtanDown ^ 2) 0 q11EdgeS001G001082F03AtanP0 q11EdgeS001G001082F03AtanP1 q11EdgeS001G001082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_488ddd084cfd5f55 : q11EdgeS001G001082F03AtanP2 = N3.frac (33868043839720571127943780080313118106721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanP2_exact : (q11EdgeS001G001082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G001082F03AtanP2 = N3.frac (33868043839720571127943780080313118106721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_488ddd084cfd5f55
  have hBridge2 : q11EdgeS001G001082F03AtanP1 = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_cab8f18a9a55fb1b
  have hBridge3 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge10 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184032724915218736561 : Int) * (184032724915218736561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33868043839720571127943780080313118106721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03AtanP1 * (q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (33868043839720571127943780080313118106721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33868043839720571127943780080313118106721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33868043839720571127943780080313118106721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F03AtanP1 * (q11EdgeS001G001082F03AtanDown ^ 2)) = q11EdgeS001G001082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03AtanDown ^ 2) 1 q11EdgeS001G001082F03AtanP1 q11EdgeS001G001082F03AtanP2 q11EdgeS001G001082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6dfce74919a4925 : q11EdgeS001G001082F03AtanP3 = N3.frac (6232828395371864396292866662035002985056199400911565982526481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanP3_exact : (q11EdgeS001G001082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G001082F03AtanP3 = N3.frac (6232828395371864396292866662035002985056199400911565982526481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6dfce74919a4925
  have hBridge2 : q11EdgeS001G001082F03AtanP2 = N3.frac (33868043839720571127943780080313118106721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_488ddd084cfd5f55
  have hBridge3 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge10 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33868043839720571127943780080313118106721 : Int) * (184032724915218736561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6232828395371864396292866662035002985056199400911565982526481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03AtanP2 * (q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (6232828395371864396292866662035002985056199400911565982526481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6232828395371864396292866662035002985056199400911565982526481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6232828395371864396292866662035002985056199400911565982526481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F03AtanP2 * (q11EdgeS001G001082F03AtanDown ^ 2)) = q11EdgeS001G001082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03AtanDown ^ 2) 2 q11EdgeS001G001082F03AtanP2 q11EdgeS001G001082F03AtanP3 q11EdgeS001G001082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0f733d95f519aec4 : q11EdgeS001G001082F03AtanP4 = N3.frac (1147044393529234527022154466125265421252536485977921950152853230784116543545371841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanP4_exact : (q11EdgeS001G001082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G001082F03AtanP4 = N3.frac (1147044393529234527022154466125265421252536485977921950152853230784116543545371841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f733d95f519aec4
  have hBridge2 : q11EdgeS001G001082F03AtanP3 = N3.frac (6232828395371864396292866662035002985056199400911565982526481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6dfce74919a4925
  have hBridge3 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge10 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6232828395371864396292866662035002985056199400911565982526481 : Int) * (184032724915218736561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1147044393529234527022154466125265421252536485977921950152853230784116543545371841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03AtanP3 * (q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (1147044393529234527022154466125265421252536485977921950152853230784116543545371841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1147044393529234527022154466125265421252536485977921950152853230784116543545371841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1147044393529234527022154466125265421252536485977921950152853230784116543545371841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F03AtanP3 * (q11EdgeS001G001082F03AtanDown ^ 2)) = q11EdgeS001G001082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03AtanDown ^ 2) 3 q11EdgeS001G001082F03AtanP3 q11EdgeS001G001082F03AtanP4 q11EdgeS001G001082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_25ea5a04bd77d8e7 : q11EdgeS001G001082F03AtanP5 = N3.frac (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanP5_exact : (q11EdgeS001G001082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G001082F03AtanP5 = N3.frac (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25ea5a04bd77d8e7
  have hBridge2 : q11EdgeS001G001082F03AtanP4 = N3.frac (1147044393529234527022154466125265421252536485977921950152853230784116543545371841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0f733d95f519aec4
  have hBridge3 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge10 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1147044393529234527022154466125265421252536485977921950152853230784116543545371841 : Int) * (184032724915218736561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03AtanP4 * (q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F03AtanP4 * (q11EdgeS001G001082F03AtanDown ^ 2)) = q11EdgeS001G001082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03AtanDown ^ 2) 4 q11EdgeS001G001082F03AtanP4 q11EdgeS001G001082F03AtanP5 q11EdgeS001G001082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9eb62214a245d944 : q11EdgeS001G001082F03AtanP6 = N3.frac (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanP6_exact : (q11EdgeS001G001082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G001082F03AtanP6 = N3.frac (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eb62214a245d944
  have hBridge2 : q11EdgeS001G001082F03AtanP5 = N3.frac (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_25ea5a04bd77d8e7
  have hBridge3 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13565866169 : Int) * (13565866169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (184032724915218736561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082F03AtanDown ^ 2) = (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanDown) := pow_two q11EdgeS001G001082F03AtanDown
  have hBridge10 : (q11EdgeS001G001082F03AtanDown ^ 2) = N3.frac (184032724915218736561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (211093705339909524267943202388472944839460673423432661159290216192565178149625491822298439898966578801 : Int) * (184032724915218736561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082F03AtanP5 * (q11EdgeS001G001082F03AtanDown ^ 2)) = N3.frac (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082F03AtanP5 * (q11EdgeS001G001082F03AtanDown ^ 2)) = q11EdgeS001G001082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082F03AtanDown ^ 2) 5 q11EdgeS001G001082F03AtanP5 q11EdgeS001G001082F03AtanP6 q11EdgeS001G001082F03AtanP5_exact hBridge19
def q11EdgeS001G001082F03AtanSeries : QI := ⟨((1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Rat) / (45045 * 2 ^ 520)), ((1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F03AtanShifted : QI := ⟨((1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Rat) / (45045 * 2 ^ 520)), ((1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G001082F03AtanPositive : QI := ⟨((4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G001082F03AtanValue : QI := ⟨((1713543648315 : Rat) / 1099511627776), ((1713543648317 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ec879dff3f5a3539 : q11EdgeS001G001082F03AtanSeries.lo = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eb73473b4e650db6 : q11EdgeS001G001082F03AtanSeries.hi = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanSeries_exact : atser q11EdgeS001G001082F03AtanRatio = q11EdgeS001G001082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082F03AtanRatio q11EdgeS001G001082F03AtanDown q11EdgeS001G001082F03AtanUp q11EdgeS001G001082F03AtanH0 q11EdgeS001G001082F03AtanP6 q11EdgeS001G001082F03AtanSeries
    q11EdgeS001G001082F03AtanDown_exact q11EdgeS001G001082F03AtanUp_exact q11EdgeS001G001082F03AtanH0_exact q11EdgeS001G001082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F03AtanDown = N3.frac (13565866169) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G001082F03AtanUp = N3.frac (6782933085) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G001082F03AtanH0 = N3.frac (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1abc0189f4fa50a2
  have hBridge7 : q11EdgeS001G001082F03AtanP6 = N3.frac (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9eb62214a245d944
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13565866169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13565866169 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13565866169 : Int) * (8947041848336142072858824653045700357018110713932395753300832950747556190030668454276912655037836095846145632913381282554613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (121374372322970498686173062473855829284183209854431924502823039806066715777763580256330692744745748107606268470586732048405454391587597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanH0) = N3.frac (121374372322970498686173062473855829284183209854431924502823039806066715777763580256330692744745748107606268470586732048405454391587597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13565866169 : Int) * (38848149806153809961745707263391528363194216507090960570953447110334287513708905067641432276479319973122268663815866243361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (527008801183545878570501274345420706823460366490006610615210292228014721262942758971149562742195461251505373766988494316240110754009 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanP6) = N3.frac (527008801183545878570501274345420706823460366490006610615210292228014721262942758971149562742195461251505373766988494316240110754009) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (527008801183545878570501274345420706823460366490006610615210292228014721262942758971149562742195461251505373766988494316240110754009 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (527008801183545878570501274345420706823460366490006610615210292228014721262942758971149562742195461251505373766988494316240110754009 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanP6) / (13 : Rat)) = N3.frac (527008801183545878570501274345420706823460366490006610615210292228014721262942758971149562742195461251505373766988494316240110754009) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((121374372322970498686173062473855829284183209854431924502823039806066715777763580256330692744745748107606268470586732048405454391587597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (527008801183545878570501274345420706823460366490006610615210292228014721262942758971149562742195461251505373766988494316240110754009 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanH0) - ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanP6) / (13 : Rat))) = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((121374372322970498686173062473855829284183209854431924502823039806066715777763580256330692744745748107606268470586732048405454391587597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (527008801183545878570501274345420706823460366490006610615210292228014721262942758971149562742195461251505373766988494316240110754009 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1907523963029857548068781680519928762919762661814331384599040502196543816340862631601592492424657433354873660785975958783417785744369245020745121663436094329121 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanH0) + ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanP6) / (13 : Rat))) = N3.frac (1907523963029857548068781680519928762919762661814331384599040502196543816340862631601592492424657433354873660785975958783417785744369245020745121663436094329121) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6782933085 : Int) * 1099511627776 - (13565866169 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G001082F03AtanUp - q11EdgeS001G001082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1907523963029857548068781680519928762919762661814331384599040502196543816340862631601592492424657433354873660785975958783417785744369245020745121663436094329121 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanH0) + ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F03AtanUp - q11EdgeS001G001082F03AtanDown)) = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082F03AtanSeries.lo = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec879dff3f5a3539
  have hBridge52 : q11EdgeS001G001082F03AtanSeries.hi = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb73473b4e650db6
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanH0) - ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanP6) / (13 : Rat))) = q11EdgeS001G001082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanH0) + ((q11EdgeS001G001082F03AtanDown * q11EdgeS001G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G001082F03AtanUp - q11EdgeS001G001082F03AtanDown)) = q11EdgeS001G001082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8b4d7572490ace03 : q11EdgeS001G001082F03AtanShifted.lo = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_253e22168b1cedd1 : q11EdgeS001G001082F03AtanShifted.hi = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanShifted_exact : atanS q11EdgeS001G001082F03AtanReduced = q11EdgeS001G001082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082F03AtanReduced q11EdgeS001G001082F03AtanRatio q11EdgeS001G001082F03AtanIndex q11EdgeS001G001082F03AtanSeries q11EdgeS001G001082F03AtanShifted
    q11EdgeS001G001082F03AtanIndex_exact q11EdgeS001G001082F03AtanRatio_exact q11EdgeS001G001082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F03AtanSeries.lo = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec879dff3f5a3539
  have hBridge5 : q11EdgeS001G001082F03AtanSeries.hi = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb73473b4e650db6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082F03AtanSeries.lo) = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082F03AtanSeries.hi) = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082F03AtanShifted.lo = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b4d7572490ace03
  have hBridge17 : q11EdgeS001G001082F03AtanShifted.hi = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_253e22168b1cedd1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082F03AtanSeries.lo) = q11EdgeS001G001082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082F03AtanSeries.hi) = q11EdgeS001G001082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4f6c54b0600b4e39 : q11EdgeS001G001082F03AtanPositive.lo = N3.frac (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_34d885a4d5ffd4df : q11EdgeS001G001082F03AtanPositive.hi = N3.frac (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082F03AtanPositive_exact : atanP q11EdgeS001G001082F03AtanMagnitude = q11EdgeS001G001082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082F03AtanMagnitude q11EdgeS001G001082F03AtanReduced q11EdgeS001G001082F03AtanShifted q11EdgeS001G001082F03AtanPositive
    q11EdgeS001G001082F03AtanReduced_exact q11EdgeS001G001082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F03AtanMagnitude = N3.frac (51389531838172865283) (634048330000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (634048330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634048329999999999 rfl
  have hInt7 : (1 : Int) * 634048330000000000 < (51389531838172865283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50755483508172865282 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082F03AtanShifted.lo = N3.frac (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b4d7572490ace03
  have hBridge24 : q11EdgeS001G001082F03AtanShifted.hi = N3.frac (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_253e22168b1cedd1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1907523963170476711517765550582512810135795838056776987935384127686994541587187501576728834782976621767368656626870362895781547072694699085218662475057935307041 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F03AtanShifted.hi) = N3.frac (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1907523963029857548068778028348936560946824168240500170833542215616204040595051068194267352282639081161553990719506155368871312812129039790479510119468569046751 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F03AtanShifted.lo) = N3.frac (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082F03AtanPositive.lo = N3.frac (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f6c54b0600b4e39
  have hBridge46 : q11EdgeS001G001082F03AtanPositive.hi = N3.frac (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34d885a4d5ffd4df
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082F03AtanShifted.hi) = q11EdgeS001G001082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082F03AtanShifted.lo) = q11EdgeS001G001082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082F03AtanValue_exact : atanI q11EdgeS001G001082F03AtanArgument = q11EdgeS001G001082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082F03AtanArgument q11EdgeS001G001082F03AtanMagnitude q11EdgeS001G001082F03AtanPositive q11EdgeS001G001082F03AtanValue
    q11EdgeS001G001082F03AtanMagnitude_exact q11EdgeS001G001082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F03AtanArgument = N3.frac (51389531838172865283) (634048330000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (634048330000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 634048329999999999 rfl
  have hInt7 : (0 : Int) * 634048330000000000 ≤ (51389531838172865283 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51389531838172865283 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082F03AtanPositive.lo = N3.frac (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f6c54b0600b4e39
  have hBridge10 : q11EdgeS001G001082F03AtanPositive.hi = N3.frac (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34d885a4d5ffd4df
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713543648315 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1601060004952315283136261558925031869114622784066894686447945985052288484614685877947248003160352866553328627351854910735056697153043701864738926156000671680112748749737951232 rfl
  have hInt13 : (4595891463459996482408820914625995020172053786944543099130668798104165411168605607972726575229083903750563959853141359335846396469618715622916675292728872325800846708880374307 : Int) * 1099511627776 < ((1713543648315 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1347937593701318927558621038946952207117350035213302382397551208465518452566285428547090023016054188623905186378663957237147129269144448737004744349268166719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G001082F03AtanPositive.lo) = N3.frac (1713543648315) 1099511627776 := root129_rdn_cert (1713543648315 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713543648317 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1601060021164677624729130427540607512165299786797157848946059977942973384306691106646162406031295210189682531881539552321946703609656887228864020325039859385878453218101428223 rfl
  have hInt17 : (4595891463462678580115082540845459027277258769197671727113411035096203727540667727450570688850618367304478343044085120371752063109464350034164778477032298244601839536504374749 : Int) * 1099511627776 ≤ (1713543648317 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1347937577488956585965752170331376564066673032483039219899437215574833552874280199848175620145111844987551281848979315650257122812531263372879650180228979014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G001082F03AtanPositive.hi) = N3.frac (1713543648317) 1099511627776 := root129_rup_cert (1713543648317 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082F03AtanValue.lo = N3.frac (1713543648315) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082F03AtanValue.hi = N3.frac (1713543648317) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713543648315 : Int) * 1099511627776 = (1713543648315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082F03AtanPositive.lo) = q11EdgeS001G001082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713543648317 : Int) * 1099511627776 = (1713543648317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082F03AtanPositive.hi) = q11EdgeS001G001082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082F03 : EV := ⟨⟨((5159957429609 : Rat) / 1099511627776), ((322497339351 : Rat) / 68719476736)⟩, ⟨((3904748689141 : Rat) / 2199023255552), ((3904748689143 : Rat) / 2199023255552)⟩, ⟨((1713543648315 : Rat) / 1099511627776), ((1713543648317 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082F03AtU_exact : edge q11EdgeS001G001082F03U q11EdgeS001G001082Y = q11EdgeS001G001082F03 := by
  refine q11Edge082_exact q11EdgeS001G001082F03U q11EdgeS001G001082Y q11EdgeS001G001082F03LogArgument q11EdgeS001G001082F03AtanArgument q11EdgeS001G001082F03LogValue q11EdgeS001G001082F03AtanValue q11EdgeS001G001082F03
    q11EdgeS001G001082F03LogArgument_exact q11EdgeS001G001082F03AtanArgument_exact q11EdgeS001G001082F03LogValue_exact q11EdgeS001G001082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082F03U = N3.frac (1181959232277975901509) (200202768009426205000) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (200202768009426205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200202768009426204999 rfl
  have hInt18 : (0 : Int) * 200202768009426205000 ≤ (1181959232277975901509 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181959232277975901509 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082F03LogValue.lo = N3.frac (3904748689141) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082F03LogValue.hi = N3.frac (3904748689143) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3904748689141 : Int) * (2199023255552 : Int) = (3904748689141 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.lo) = N3.frac (3904748689141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3904748689143 : Int) * (2199023255552 : Int) = (3904748689143 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.hi) = N3.frac (3904748689143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082F03AtanValue.lo = N3.frac (1713543648315) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082F03AtanValue.hi = N3.frac (1713543648317) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3904748689141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705725433589 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.lo) - (1 : Rat)) = N3.frac (1705725433589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1181959232277975901509 : Int) * (1705725433589 : Int) * (440250542678610211942600540160000 : Int) = (2016097923961872008776732184385801 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.lo) - (1 : Rat))) = N3.frac (2016097923961872008776732184385801) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1713543648315 : Int) * (343945736467664228080156672 : Int) = (39044997246427125735703125 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.lo) = N3.frac (39044997246427125735703125) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2016097923961872008776732184385801 : Int) * 343945736467664228080156672 + (39044997246427125735703125 : Int) * 440250542678610211942600540160000) * (440250542678610211942600540160000 : Int) = (2066075520437298729718432184385801 : Int) * 440250542678610211942600540160000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.lo)) = N3.frac (2066075520437298729718432184385801) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3904748689143 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1705725433591 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.hi) - (1 : Rat)) = N3.frac (1705725433591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8306614012803966263067934720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1181959232277975901509 : Int) * (1705725433591 : Int) * (8306614012803966263067934720000 : Int) = (38039583471023319381911096909223 : Int) * 200202768009426205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.hi) - (1 : Rat))) = N3.frac (38039583471023319381911096909223) (8306614012803966263067934720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1713543648317 : Int) * (343945736467664228080156672 : Int) = (39044997246472697959421875 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.hi) = N3.frac (39044997246472697959421875) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8306614012803966263067934720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (440250542678610211942600540160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((38039583471023319381911096909223 : Int) * 343945736467664228080156672 + (39044997246472697959421875 : Int) * 8306614012803966263067934720000) * (440250542678610211942600540160000 : Int) = (2066075520439720980629348136188819 : Int) * 8306614012803966263067934720000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.hi)) = N3.frac (2066075520439720980629348136188819) (440250542678610211942600540160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5159957429609 : Int) * 440250542678610211942600540160000 ≤ (2066075520437298729718432184385801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271778657330639353650850694168576 rfl
  have hInt80 : (2066075520437298729718432184385801 : Int) * 1099511627776 < ((5159957429609 : Int)+1) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168471885347970858291749845991423 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.lo))) = N3.frac (5159957429609) 1099511627776 := root129_rdn_cert (5159957429609 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (440250542678610211942600540160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5159957429616 : Int)-1) * 440250542678610211942600540160000 < (2066075520439720980629348136188819 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293568443202075016055930742636543 rfl
  have hInt84 : (2066075520439720980629348136188819 : Int) * 1099511627776 ≤ (5159957429616 : Int) * 440250542678610211942600540160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146682099476535195886669797523456 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.hi))) = N3.frac (5159957429616) 1099511627776 := root129_rup_cert (5159957429616 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082F03.g.lo = N3.frac (5159957429609) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5159957429609 : Int) * 1099511627776 = (5159957429609 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.lo))) = q11EdgeS001G001082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082F03.g.hi = N3.frac (322497339351) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5159957429616 : Int) * 68719476736 = (322497339351 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082F03AtanValue.hi))) = q11EdgeS001G001082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082F03.l.lo = N3.frac (3904748689141) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3904748689141 : Int) * 2199023255552 = (3904748689141 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.lo) = q11EdgeS001G001082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082F03.l.hi = N3.frac (3904748689143) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3904748689143 : Int) * 2199023255552 = (3904748689143 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082F03LogValue.hi) = q11EdgeS001G001082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082F03.a.lo = N3.frac (1713543648315) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1713543648315 : Int) * 1099511627776 = (1713543648315 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082F03AtanValue.lo = q11EdgeS001G001082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082F03.a.hi = N3.frac (1713543648317) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1713543648317 : Int) * 1099511627776 = (1713543648317 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082F03AtanValue.hi = q11EdgeS001G001082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082F03_exact : edge (q11EdgeS001G001082X + frequencyEdge 3) q11EdgeS001G001082Y = q11EdgeS001G001082F03 := by
  rw [q11EdgeS001G001082F03U_exact]
  exact q11EdgeS001G001082F03AtU_exact

end Li2Lean.P0.Q11Data
end
