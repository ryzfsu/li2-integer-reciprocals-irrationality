/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G030.Coordinates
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
def q11EdgeS003G030082P08U : Rat := ((337582983581221231 : Rat) / 316118710728845000)
def q11EdgeS003G030082P08LogArgument : Rat := ((131475032180555584843073905990155361 : Rat) / 99931039272867182911115034025000000)
def q11EdgeS003G030082P08AtanArgument : Rat := ((48226140511603033 : Rat) / 18905112890625000)
theorem q11EdgeS003G030082P08U_exact : q11EdgeS003G030082X - pinnedEdge 8 = q11EdgeS003G030082P08U := by
  have hBridge1 : q11EdgeS003G030082X = N3.frac (732731371992277481) (316118710728845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((732731371992277481 : Int) * 32 - (40 : Int) * 316118710728845000) * (316118710728845000 : Int) = (337582983581221231 : Int) * 316118710728845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G030082X - pinnedEdge 8) = N3.frac (337582983581221231) (316118710728845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G030082P08U = N3.frac (337582983581221231) (316118710728845000) := rfl
  have hInt9 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (337582983581221231 : Int) * 316118710728845000 = (337582983581221231 : Int) * 316118710728845000 := rfl
  have hBridge12 : (q11EdgeS003G030082X - pinnedEdge 8) = q11EdgeS003G030082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G030082P08LogArgument_exact : q11EdgeS003G030082P08U ^ 2 + q11EdgeS003G030082Y ^ 2 = q11EdgeS003G030082P08LogArgument := by
  have hBridge1 : q11EdgeS003G030082P08U = N3.frac (337582983581221231) (316118710728845000) := rfl
  have hInt2 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (337582983581221231 : Int) * (337582983581221231 : Int) * (99931039272867182911115034025000000 : Int) = (113962270803599083225642265365155361 : Int) * 316118710728845000 * 316118710728845000 := rfl
  have hBridge6 : (q11EdgeS003G030082P08U * q11EdgeS003G030082P08U) = N3.frac (113962270803599083225642265365155361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08U ^ 2) = (q11EdgeS003G030082P08U * q11EdgeS003G030082P08U) := pow_two q11EdgeS003G030082P08U
  have hBridge8 : (q11EdgeS003G030082P08U ^ 2) = N3.frac (113962270803599083225642265365155361) (99931039272867182911115034025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt10 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26467158046875 : Int) * (26467158046875 : Int) * (3997241570914687316444601361 : Int) = (700510455078260064697265625 : Int) * 63223742145769 * 63223742145769 := rfl
  have hBridge14 : (q11EdgeS003G030082Y * q11EdgeS003G030082Y) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G030082Y ^ 2) = (q11EdgeS003G030082Y * q11EdgeS003G030082Y) := pow_two q11EdgeS003G030082Y
  have hBridge16 : (q11EdgeS003G030082Y ^ 2) = N3.frac (700510455078260064697265625) (3997241570914687316444601361) := hBridge15.trans hBridge14
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3997241570914687316444601361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((113962270803599083225642265365155361 : Int) * 3997241570914687316444601361 + (700510455078260064697265625 : Int) * 99931039272867182911115034025000000) * (99931039272867182911115034025000000 : Int) = (131475032180555584843073905990155361 : Int) * 99931039272867182911115034025000000 * 3997241570914687316444601361 := rfl
  have hBridge21 : ((q11EdgeS003G030082P08U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G030082P08LogArgument = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := rfl
  have hInt23 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131475032180555584843073905990155361 : Int) * 99931039272867182911115034025000000 = (131475032180555584843073905990155361 : Int) * 99931039272867182911115034025000000 := rfl
  have hBridge26 : ((q11EdgeS003G030082P08U ^ 2) + (q11EdgeS003G030082Y ^ 2)) = q11EdgeS003G030082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G030082P08AtanArgument_exact : q11EdgeS003G030082P08U / q11EdgeS003G030082Y = q11EdgeS003G030082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G030082P08U = N3.frac (337582983581221231) (316118710728845000) := rfl
  have hBridge2 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
  have hInt3 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (18905112890625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (26467158046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (337582983581221231 : Int) * 63223742145769 * (18905112890625000 : Int) = (48226140511603033 : Int) * 316118710728845000 * (26467158046875 : Int) := rfl
  have hBridge8 : (q11EdgeS003G030082P08U / q11EdgeS003G030082Y) = N3.frac (48226140511603033) (18905112890625000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G030082P08AtanArgument = N3.frac (48226140511603033) (18905112890625000) := rfl
  have hInt10 : (18905112890625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (18905112890625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48226140511603033 : Int) * 18905112890625000 = (48226140511603033 : Int) * 18905112890625000 := rfl
  have hBridge13 : (q11EdgeS003G030082P08U / q11EdgeS003G030082Y) = q11EdgeS003G030082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G030082P08LogK : Int := 0
def q11EdgeS003G030082P08LogDown : Rat := ((180822604889 : Rat) / 137438953472)
def q11EdgeS003G030082P08LogUp : Rat := ((1446580839113 : Rat) / 1099511627776)
def q11EdgeS003G030082P08LogY : Rat := ((43383651417 : Rat) / 318261558361)
theorem q11EdgeS003G030082P08LogK_exact : logRed q11EdgeS003G030082P08LogArgument = q11EdgeS003G030082P08LogK := by
  have hBridge1 : q11EdgeS003G030082P08LogArgument = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := rfl
  have hInt2 : (99931039272867182911115034025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-34976880733757460128370349639521759 : Int) * 131475032180555584843073905990155361 + (46017599271528879329790350260811926 : Int) * 99931039272867182911115034025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G030082P08LogArgument.num = (131475032180555584843073905990155361 : Int) ∧ q11EdgeS003G030082P08LogArgument.den = (99931039272867182911115034025000000 : Nat) := N3.canonical hInt2 (-34976880733757460128370349639521759) (46017599271528879329790350260811926) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 116 ≤ 131475032180555584843073905990155361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131475032180555584843073905990155361 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131475032180555584843073905990155361 = 116 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 116 ≤ 99931039272867182911115034025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (99931039272867182911115034025000000 : Nat) < 2 ^ (116 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 99931039272867182911115034025000000 = 116 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131475032180555584843073905990155361 : Int) * 1 * (99931039272867182911115034025000000 : Int) = (131475032180555584843073905990155361 : Int) * 99931039272867182911115034025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G030082P08LogArgument / pow2z (0 : Int)) = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (131475032180555584843073905990155361 : Int) * 3 ≤ (4 : Int) * 99931039272867182911115034025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5299060549801977115238418129533917 rfl
  have hBridge42 : (q11EdgeS003G030082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt45 : (2 : Int) * 99931039272867182911115034025000000 ≤ (131475032180555584843073905990155361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194563017995932388706991649920466083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G030082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (116 : Int) - 116 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G030082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G030082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131475032180555584843073905990155361 : Int) - (Nat.log2 99931039272867182911115034025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G030082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G030082P08LogDown_exact : rdn (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK) = q11EdgeS003G030082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogArgument = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131475032180555584843073905990155361 : Int) * 1 * (99931039272867182911115034025000000 : Int) = (131475032180555584843073905990155361 : Int) * 99931039272867182911115034025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK) = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99931039272867182911115034025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1446580839112 : Int) * 99931039272867182911115034025000000 ≤ (131475032180555584843073905990155361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66218037167491063263187218442907136 rfl
  have hInt18 : (131475032180555584843073905990155361 : Int) * 1099511627776 < ((1446580839112 : Int)+1) * 99931039272867182911115034025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33713002105376119647927815582092863 rfl
  have hBridge19 : (rdn (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK)) = N3.frac (1446580839112) 1099511627776 := root129_rdn_cert (1446580839112 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P08LogDown = N3.frac (180822604889) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1446580839112 : Int) * 137438953472 = (180822604889 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK)) = q11EdgeS003G030082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P08LogUp_exact : rup (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK) = q11EdgeS003G030082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G030082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G030082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogArgument = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := rfl
  have hInt10 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (99931039272867182911115034025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131475032180555584843073905990155361 : Int) * 1 * (99931039272867182911115034025000000 : Int) = (131475032180555584843073905990155361 : Int) * 99931039272867182911115034025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK) = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (99931039272867182911115034025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1446580839113 : Int)-1) * 99931039272867182911115034025000000 < (131475032180555584843073905990155361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66218037167491063263187218442907135 rfl
  have hInt18 : (131475032180555584843073905990155361 : Int) * 1099511627776 ≤ (1446580839113 : Int) * 99931039272867182911115034025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33713002105376119647927815582092864 rfl
  have hBridge19 : (rup (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK)) = N3.frac (1446580839113) 1099511627776 := root129_rup_cert (1446580839113 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G030082P08LogUp = N3.frac (1446580839113) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1446580839113 : Int) * 1099511627776 = (1446580839113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G030082P08LogArgument / pow2z q11EdgeS003G030082P08LogK)) = q11EdgeS003G030082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G030082P08LogY_exact : logCoordinate q11EdgeS003G030082P08LogDown = q11EdgeS003G030082P08LogY := by
  have hBridge1 : q11EdgeS003G030082P08LogDown = N3.frac (180822604889) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((180822604889 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (43383651417 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G030082P08LogDown - (1 : Rat)) = N3.frac (43383651417) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((180822604889 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (318261558361 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G030082P08LogDown + (1 : Rat)) = N3.frac (318261558361) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43383651417 : Int) * 137438953472 * (318261558361 : Int) = (43383651417 : Int) * 137438953472 * (318261558361 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G030082P08LogDown - (1 : Rat)) / (q11EdgeS003G030082P08LogDown + (1 : Rat))) = N3.frac (43383651417) (318261558361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G030082P08LogDown = ((q11EdgeS003G030082P08LogDown - (1 : Rat)) / (q11EdgeS003G030082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G030082P08LogDown = N3.frac (43383651417) (318261558361) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt23 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43383651417 : Int) * 318261558361 = (43383651417 : Int) * 318261558361 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G030082P08LogDown = q11EdgeS003G030082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G030082P08LogH0 : Rat := ((4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452 : Rat) / 4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385)
def q11EdgeS003G030082P08LogH1 : Rat := ((40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809 : Rat) / 121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555)
def q11EdgeS003G030082P08LogH2 : Rat := ((81097149344647106391310215615278671382101347530075911523030282303115872 : Rat) / 400097501443862827654491842413116339205664066608917310580265416183451985)
def q11EdgeS003G030082P08LogH3 : Rat := ((114513092853318585237975514623373137739559360855 : Rat) / 790000679825188203195387838369683777898782538157)
def q11EdgeS003G030082P08LogH4 : Rat := ((1131133885726540194040532 : Rat) / 10027751533506848691625779)
def q11EdgeS003G030082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P08LogP1 : Rat := ((1882141210271766107889 : Rat) / 101290419530372209006321)
def q11EdgeS003G030082P08LogP2 : Rat := ((3542455535403268482352242828777135588036321 : Rat) / 10259749088638807833706335563242646466217955041)
def q11EdgeS003G030082P08LogP3 : Rat := ((6667401548737824932555703885466593713107316315043070270536636369 : Rat) / 1039214289464578773128550240034068413521205367815369637870819262814161)
def q11EdgeS003G030082P08LogP4 : Rat := ((12548991220309257559962130325789923676406247995189557520212097073704134427384815215041 : Rat) / 105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681)
def q11EdgeS003G030082P08LogP5 : Rat := ((23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449 : Rat) / 10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601)
def q11EdgeS003G030082P08LogP6 : Rat := ((44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161 : Rat) / 1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921)
theorem q11EdgeS003G030082P08LogH6_exact : hsum (q11EdgeS003G030082P08LogY ^ 2) 6 0 = q11EdgeS003G030082P08LogH6 := by
  have hBridge1 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt2 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge6 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge8 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G030082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G030082P08LogH5_exact : hsum (q11EdgeS003G030082P08LogY ^ 2) 5 1 = q11EdgeS003G030082P08LogH5 := by
  have hBridge1 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt2 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge6 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge8 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1882141210271766107889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 101290419530372209006321 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH6)) = q11EdgeS003G030082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 5 0 q11EdgeS003G030082P08LogH6 q11EdgeS003G030082P08LogH5 q11EdgeS003G030082P08LogH6_exact hBridge32
theorem q11EdgeS003G030082P08LogH4_exact : hsum (q11EdgeS003G030082P08LogY ^ 2) 4 2 = q11EdgeS003G030082P08LogH4 := by
  have hBridge1 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt2 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge6 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge8 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogH4 = N3.frac (1131133885726540194040532) (10027751533506848691625779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114194614834094299069531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1882141210271766107889 : Int) * (1 : Int) * (1114194614834094299069531 : Int) = (1882141210271766107889 : Int) * 101290419530372209006321 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH5) = N3.frac (1882141210271766107889) (1114194614834094299069531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1114194614834094299069531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10027751533506848691625779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1114194614834094299069531 + (1882141210271766107889 : Int) * 9) * (10027751533506848691625779 : Int) = (1131133885726540194040532 : Int) * 9 * 1114194614834094299069531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH5)) = N3.frac (1131133885726540194040532) (10027751533506848691625779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10027751533506848691625779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10027751533506848691625779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1131133885726540194040532 : Int) * 10027751533506848691625779 = (1131133885726540194040532 : Int) * 10027751533506848691625779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH5)) = q11EdgeS003G030082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 4 1 q11EdgeS003G030082P08LogH5 q11EdgeS003G030082P08LogH4 q11EdgeS003G030082P08LogH5_exact hBridge32
theorem q11EdgeS003G030082P08LogH3_exact : hsum (q11EdgeS003G030082P08LogY ^ 2) 3 3 = q11EdgeS003G030082P08LogH3 := by
  have hBridge1 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt2 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge6 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge8 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogH3 = N3.frac (114513092853318585237975514623373137739559360855) (790000679825188203195387838369683777898782538157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P08LogH4 = N3.frac (1131133885726540194040532) (10027751533506848691625779) := rfl
  have hInt19 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10027751533506848691625779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (112857239975026886170769691195669111128397505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1882141210271766107889 : Int) * (1131133885726540194040532 : Int) * (112857239975026886170769691195669111128397505451 : Int) = (236550411184528438172260489672003801594550772 : Int) * 101290419530372209006321 * 10027751533506848691625779 := rfl
  have hBridge23 : ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH4) = N3.frac (236550411184528438172260489672003801594550772) (112857239975026886170769691195669111128397505451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (112857239975026886170769691195669111128397505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (790000679825188203195387838369683777898782538157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 112857239975026886170769691195669111128397505451 + (236550411184528438172260489672003801594550772 : Int) * 7) * (790000679825188203195387838369683777898782538157 : Int) = (114513092853318585237975514623373137739559360855 : Int) * 7 * 112857239975026886170769691195669111128397505451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH4)) = N3.frac (114513092853318585237975514623373137739559360855) (790000679825188203195387838369683777898782538157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (790000679825188203195387838369683777898782538157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (790000679825188203195387838369683777898782538157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114513092853318585237975514623373137739559360855 : Int) * 790000679825188203195387838369683777898782538157 = (114513092853318585237975514623373137739559360855 : Int) * 790000679825188203195387838369683777898782538157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH4)) = q11EdgeS003G030082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 3 2 q11EdgeS003G030082P08LogH4 q11EdgeS003G030082P08LogH3 q11EdgeS003G030082P08LogH4_exact hBridge32
theorem q11EdgeS003G030082P08LogH2_exact : hsum (q11EdgeS003G030082P08LogY ^ 2) 2 4 = q11EdgeS003G030082P08LogH2 := by
  have hBridge1 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt2 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge6 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge8 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogH2 = N3.frac (81097149344647106391310215615278671382101347530075911523030282303115872) (400097501443862827654491842413116339205664066608917310580265416183451985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P08LogH3 = N3.frac (114513092853318585237975514623373137739559360855) (790000679825188203195387838369683777898782538157) := rfl
  have hInt19 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (790000679825188203195387838369683777898782538157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80019500288772565530898368482623267841132813321783462116053083236690397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1882141210271766107889 : Int) * (114513092853318585237975514623373137739559360855 : Int) * (80019500288772565530898368482623267841132813321783462116053083236690397 : Int) = (215529811174908172082369426531080708193706841658489881395439813285095 : Int) * 101290419530372209006321 * 790000679825188203195387838369683777898782538157 := rfl
  have hBridge23 : ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH3) = N3.frac (215529811174908172082369426531080708193706841658489881395439813285095) (80019500288772565530898368482623267841132813321783462116053083236690397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80019500288772565530898368482623267841132813321783462116053083236690397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (400097501443862827654491842413116339205664066608917310580265416183451985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 80019500288772565530898368482623267841132813321783462116053083236690397 + (215529811174908172082369426531080708193706841658489881395439813285095 : Int) * 5) * (400097501443862827654491842413116339205664066608917310580265416183451985 : Int) = (81097149344647106391310215615278671382101347530075911523030282303115872 : Int) * 5 * 80019500288772565530898368482623267841132813321783462116053083236690397 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH3)) = N3.frac (81097149344647106391310215615278671382101347530075911523030282303115872) (400097501443862827654491842413116339205664066608917310580265416183451985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (400097501443862827654491842413116339205664066608917310580265416183451985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (400097501443862827654491842413116339205664066608917310580265416183451985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81097149344647106391310215615278671382101347530075911523030282303115872 : Int) * 400097501443862827654491842413116339205664066608917310580265416183451985 = (81097149344647106391310215615278671382101347530075911523030282303115872 : Int) * 400097501443862827654491842413116339205664066608917310580265416183451985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH3)) = q11EdgeS003G030082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 2 3 q11EdgeS003G030082P08LogH3 q11EdgeS003G030082P08LogH2 q11EdgeS003G030082P08LogH3_exact hBridge32
theorem q11EdgeS003G030082P08LogH1_exact : hsum (q11EdgeS003G030082P08LogY ^ 2) 1 5 = q11EdgeS003G030082P08LogH1 := by
  have hBridge1 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt2 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge6 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge8 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogH1 = N3.frac (40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809) (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P08LogH2 = N3.frac (81097149344647106391310215615278671382101347530075911523030282303115872) (400097501443862827654491842413116339205664066608917310580265416183451985) := rfl
  have hInt19 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (400097501443862827654491842413116339205664066608917310580265416183451985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40526043774302566450339499652832309260616286814455808224441832812260639334731351225580464997185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1882141210271766107889 : Int) * (81097149344647106391310215615278671382101347530075911523030282303115872 : Int) * (40526043774302566450339499652832309260616286814455808224441832812260639334731351225580464997185 : Int) = (152636286817124268484627053863673966551270278506516319062200052243955960104887835470820314208 : Int) * 101290419530372209006321 * 400097501443862827654491842413116339205664066608917310580265416183451985 := rfl
  have hBridge23 : ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH2) = N3.frac (152636286817124268484627053863673966551270278506516319062200052243955960104887835470820314208) (40526043774302566450339499652832309260616286814455808224441832812260639334731351225580464997185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40526043774302566450339499652832309260616286814455808224441832812260639334731351225580464997185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40526043774302566450339499652832309260616286814455808224441832812260639334731351225580464997185 + (152636286817124268484627053863673966551270278506516319062200052243955960104887835470820314208 : Int) * 3) * (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 : Int) = (40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809 : Int) * 3 * 40526043774302566450339499652832309260616286814455808224441832812260639334731351225580464997185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH2)) = N3.frac (40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809) (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809 : Int) * 121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 = (40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809 : Int) * 121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH2)) = q11EdgeS003G030082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 1 4 q11EdgeS003G030082P08LogH2 q11EdgeS003G030082P08LogH1 q11EdgeS003G030082P08LogH2_exact hBridge32
theorem q11EdgeS003G030082P08LogH0_exact : hsum (q11EdgeS003G030082P08LogY ^ 2) 0 6 = q11EdgeS003G030082P08LogH0 := by
  have hBridge1 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt2 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge6 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge8 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G030082P08LogH0 = N3.frac (4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452) (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G030082P08LogH1 = N3.frac (40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809) (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555) := rfl
  have hInt19 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1882141210271766107889 : Int) * (40983952634753939255793380814423331160270097649975357181628432968992507215046014731992925939809 : Int) * (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) = (25712528737898838858873219380935736753642033073721171381445365625559064564540552893595932501182257119944306471351067 : Int) * 101290419530372209006321 * 121578131322907699351018498958496927781848860443367424673325498436781918004194053676741394991555 := rfl
  have hBridge23 : ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH1) = N3.frac (25712528737898838858873219380935736753642033073721171381445365625559064564540552893595932501182257119944306471351067) (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 + (25712528737898838858873219380935736753642033073721171381445365625559064564540552893595932501182257119944306471351067 : Int) * 1) * (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) = (4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452 : Int) * 1 * 4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH1)) = N3.frac (4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452) (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452 : Int) * 4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 = (4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452 : Int) * 4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G030082P08LogY ^ 2) * q11EdgeS003G030082P08LogH1)) = q11EdgeS003G030082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 0 5 q11EdgeS003G030082P08LogH1 q11EdgeS003G030082P08LogH0 q11EdgeS003G030082P08LogH1_exact hBridge32
theorem q11EdgeS003G030082P08LogP0_exact : (q11EdgeS003G030082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P08LogP0 := by
  have hBridge1 : q11EdgeS003G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G030082P08LogP1_exact : (q11EdgeS003G030082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P08LogP1 := by
  have hBridge1 : q11EdgeS003G030082P08LogP1 = N3.frac (1882141210271766107889) (101290419530372209006321) := rfl
  have hBridge2 : q11EdgeS003G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt4 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge8 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge10 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1882141210271766107889 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 1 * 101290419530372209006321 := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogP0 * (q11EdgeS003G030082P08LogY ^ 2)) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1882141210271766107889 : Int) * 101290419530372209006321 = (1882141210271766107889 : Int) * 101290419530372209006321 := rfl
  have hBridge19 : (q11EdgeS003G030082P08LogP0 * (q11EdgeS003G030082P08LogY ^ 2)) = q11EdgeS003G030082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 0 q11EdgeS003G030082P08LogP0 q11EdgeS003G030082P08LogP1 q11EdgeS003G030082P08LogP0_exact hBridge19
theorem q11EdgeS003G030082P08LogP2_exact : (q11EdgeS003G030082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P08LogP2 := by
  have hBridge1 : q11EdgeS003G030082P08LogP2 = N3.frac (3542455535403268482352242828777135588036321) (10259749088638807833706335563242646466217955041) := rfl
  have hBridge2 : q11EdgeS003G030082P08LogP1 = N3.frac (1882141210271766107889) (101290419530372209006321) := rfl
  have hBridge3 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt4 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge8 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge10 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge9.trans hBridge8
  have hInt11 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10259749088638807833706335563242646466217955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1882141210271766107889 : Int) * (1882141210271766107889 : Int) * (10259749088638807833706335563242646466217955041 : Int) = (3542455535403268482352242828777135588036321 : Int) * 101290419530372209006321 * 101290419530372209006321 := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogP1 * (q11EdgeS003G030082P08LogY ^ 2)) = N3.frac (3542455535403268482352242828777135588036321) (10259749088638807833706335563242646466217955041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10259749088638807833706335563242646466217955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10259749088638807833706335563242646466217955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3542455535403268482352242828777135588036321 : Int) * 10259749088638807833706335563242646466217955041 = (3542455535403268482352242828777135588036321 : Int) * 10259749088638807833706335563242646466217955041 := rfl
  have hBridge19 : (q11EdgeS003G030082P08LogP1 * (q11EdgeS003G030082P08LogY ^ 2)) = q11EdgeS003G030082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 1 q11EdgeS003G030082P08LogP1 q11EdgeS003G030082P08LogP2 q11EdgeS003G030082P08LogP1_exact hBridge19
theorem q11EdgeS003G030082P08LogP3_exact : (q11EdgeS003G030082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P08LogP3 := by
  have hBridge1 : q11EdgeS003G030082P08LogP3 = N3.frac (6667401548737824932555703885466593713107316315043070270536636369) (1039214289464578773128550240034068413521205367815369637870819262814161) := rfl
  have hBridge2 : q11EdgeS003G030082P08LogP2 = N3.frac (3542455535403268482352242828777135588036321) (10259749088638807833706335563242646466217955041) := rfl
  have hBridge3 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt4 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge8 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge10 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge9.trans hBridge8
  have hInt11 : (10259749088638807833706335563242646466217955041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1039214289464578773128550240034068413521205367815369637870819262814161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3542455535403268482352242828777135588036321 : Int) * (1882141210271766107889 : Int) * (1039214289464578773128550240034068413521205367815369637870819262814161 : Int) = (6667401548737824932555703885466593713107316315043070270536636369 : Int) * 10259749088638807833706335563242646466217955041 * 101290419530372209006321 := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogP2 * (q11EdgeS003G030082P08LogY ^ 2)) = N3.frac (6667401548737824932555703885466593713107316315043070270536636369) (1039214289464578773128550240034068413521205367815369637870819262814161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1039214289464578773128550240034068413521205367815369637870819262814161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1039214289464578773128550240034068413521205367815369637870819262814161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6667401548737824932555703885466593713107316315043070270536636369 : Int) * 1039214289464578773128550240034068413521205367815369637870819262814161 = (6667401548737824932555703885466593713107316315043070270536636369 : Int) * 1039214289464578773128550240034068413521205367815369637870819262814161 := rfl
  have hBridge19 : (q11EdgeS003G030082P08LogP2 * (q11EdgeS003G030082P08LogY ^ 2)) = q11EdgeS003G030082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 2 q11EdgeS003G030082P08LogP2 q11EdgeS003G030082P08LogP3 q11EdgeS003G030082P08LogP2_exact hBridge19
theorem q11EdgeS003G030082P08LogP4_exact : (q11EdgeS003G030082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P08LogP4 := by
  have hBridge1 : q11EdgeS003G030082P08LogP4 = N3.frac (12548991220309257559962130325789923676406247995189557520212097073704134427384815215041) (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681) := rfl
  have hBridge2 : q11EdgeS003G030082P08LogP3 = N3.frac (6667401548737824932555703885466593713107316315043070270536636369) (1039214289464578773128550240034068413521205367815369637870819262814161) := rfl
  have hBridge3 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt4 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge8 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge10 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge9.trans hBridge8
  have hInt11 : (1039214289464578773128550240034068413521205367815369637870819262814161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6667401548737824932555703885466593713107316315043070270536636369 : Int) * (1882141210271766107889 : Int) * (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 : Int) = (12548991220309257559962130325789923676406247995189557520212097073704134427384815215041 : Int) * 1039214289464578773128550240034068413521205367815369637870819262814161 * 101290419530372209006321 := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogP3 * (q11EdgeS003G030082P08LogY ^ 2)) = N3.frac (12548991220309257559962130325789923676406247995189557520212097073704134427384815215041) (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12548991220309257559962130325789923676406247995189557520212097073704134427384815215041 : Int) * 105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 = (12548991220309257559962130325789923676406247995189557520212097073704134427384815215041 : Int) * 105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 := rfl
  have hBridge19 : (q11EdgeS003G030082P08LogP3 * (q11EdgeS003G030082P08LogY ^ 2)) = q11EdgeS003G030082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 3 q11EdgeS003G030082P08LogP3 q11EdgeS003G030082P08LogP4 q11EdgeS003G030082P08LogP3_exact hBridge19
theorem q11EdgeS003G030082P08LogP5_exact : (q11EdgeS003G030082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P08LogP5 := by
  have hBridge1 : q11EdgeS003G030082P08LogP5 = N3.frac (23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449) (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601) := rfl
  have hBridge2 : q11EdgeS003G030082P08LogP4 = N3.frac (12548991220309257559962130325789923676406247995189557520212097073704134427384815215041) (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681) := rfl
  have hBridge3 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt4 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge8 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge10 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge9.trans hBridge8
  have hInt11 : (105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12548991220309257559962130325789923676406247995189557520212097073704134427384815215041 : Int) * (1882141210271766107889 : Int) * (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 : Int) = (23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449 : Int) * 105262451361824847922959739358005998079522822894690410972576189122754907362938574611897311681 * 101290419530372209006321 := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogP4 * (q11EdgeS003G030082P08LogY ^ 2)) = N3.frac (23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449) (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449 : Int) * 10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 = (23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449 : Int) * 10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 := rfl
  have hBridge19 : (q11EdgeS003G030082P08LogP4 * (q11EdgeS003G030082P08LogY ^ 2)) = q11EdgeS003G030082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 4 q11EdgeS003G030082P08LogP4 q11EdgeS003G030082P08LogP5 q11EdgeS003G030082P08LogP4_exact hBridge19
theorem q11EdgeS003G030082P08LogP6_exact : (q11EdgeS003G030082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P08LogP6 := by
  have hBridge1 : q11EdgeS003G030082P08LogP6 = N3.frac (44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161) (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921) := rfl
  have hBridge2 : q11EdgeS003G030082P08LogP5 = N3.frac (23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449) (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601) := rfl
  have hBridge3 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hInt4 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge8 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge10 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge9.trans hBridge8
  have hInt11 : (10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23618973523082633099985450983546098350991807170217443886910971084983090824655932226121698867461161141558449 : Int) * (1882141210271766107889 : Int) * (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 : Int) = (44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161 : Int) * 10662077859234638304919338538750532195078973600234217761127831107827496934693179768818871402806513946535276236135601 * 101290419530372209006321 := rfl
  have hBridge15 : (q11EdgeS003G030082P08LogP5 * (q11EdgeS003G030082P08LogY ^ 2)) = N3.frac (44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161) (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161 : Int) * 1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 = (44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161 : Int) * 1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 := rfl
  have hBridge19 : (q11EdgeS003G030082P08LogP5 * (q11EdgeS003G030082P08LogY ^ 2)) = q11EdgeS003G030082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08LogY ^ 2) 5 q11EdgeS003G030082P08LogP5 q11EdgeS003G030082P08LogP6 q11EdgeS003G030082P08LogP5_exact hBridge19
def q11EdgeS003G030082P08LogPositive : QI := ⟨((37704538419 : Rat) / 137438953472), ((301636307379 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082P08LogPositive_exact : logPos q11EdgeS003G030082P08LogArgument q11EdgeS003G030082P08LogK = q11EdgeS003G030082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G030082P08LogArgument q11EdgeS003G030082P08LogK q11EdgeS003G030082P08LogDown q11EdgeS003G030082P08LogUp q11EdgeS003G030082P08LogY q11EdgeS003G030082P08LogH0 q11EdgeS003G030082P08LogP6 q11EdgeS003G030082P08LogPositive
    q11EdgeS003G030082P08LogDown_exact q11EdgeS003G030082P08LogUp_exact q11EdgeS003G030082P08LogY_exact q11EdgeS003G030082P08LogH0_exact q11EdgeS003G030082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P08LogDown = N3.frac (180822604889) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G030082P08LogUp = N3.frac (1446580839113) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082P08LogY = N3.frac (43383651417) (318261558361) := rfl
  have hBridge7 : q11EdgeS003G030082P08LogH0 = N3.frac (4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452) (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385) := rfl
  have hBridge8 : q11EdgeS003G030082P08LogP6 = N3.frac (44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161) (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (180822604889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180822604888 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G030082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (318261558361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 318261558360 rfl
  have hInt15 : (0 : Int) * 318261558361 ≤ (43383651417 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43383651417 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G030082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43383651417 : Int) * (4130612504543234586252818556799890631859046869163895009415660342139145384421414763888861422581690126536025657383557452 : Int) * (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 : Int) = (179201053035805018095650500501955470196296764049671627330474941144235639468023120346531723286302776656349558812496528764960709484 : Int) * 318261558361 * 4104899975805335747393945337418954895105404836090173838034214976513586319856874210995265490080507869416081350912206385 := rfl
  have hBridge21 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0) = N3.frac (179201053035805018095650500501955470196296764049671627330474941144235639468023120346531723286302776656349558812496528764960709484) (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (179201053035805018095650500501955470196296764049671627330474941144235639468023120346531723286302776656349558812496528764960709484 : Int) * (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 : Int) = (358402106071610036191301001003910940392593528099343254660949882288471278936046240693063446572605553312699117624993057529921418968 : Int) * 1 * 1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) = N3.frac (358402106071610036191301001003910940392593528099343254660949882288471278936046240693063446572605553312699117624993057529921418968) (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (343711770163579236163733944693203681598117398608289927240841479634460155623028517536249163520031914603620450453349321341256865001142187573223299263481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43383651417 : Int) * (44454243412111546499494176995479992237439434775700380257994115923125137877077088162544817972327041017436219516897277852533504161 : Int) * (343711770163579236163733944693203681598117398608289927240841479634460155623028517536249163520031914603620450453349321341256865001142187573223299263481 : Int) = (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137 : Int) * 318261558361 * 1079966339427369320018390723037196438853885973190758686975879108956563950741763575852514718844159309686025415789280294547312807001222133921 := rfl
  have hBridge31 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) = N3.frac (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137) (343711770163579236163733944693203681598117398608289927240841479634460155623028517536249163520031914603620450453349321341256865001142187573223299263481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (318261558361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43383651417 : Int) * (43383651417 : Int) * (101290419530372209006321 : Int) = (1882141210271766107889 : Int) * 318261558361 * 318261558361 := rfl
  have hBridge36 : (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) = N3.frac (1882141210271766107889) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G030082P08LogY ^ 2) = (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogY) := pow_two q11EdgeS003G030082P08LogY
  have hBridge38 : (q11EdgeS003G030082P08LogY ^ 2) = N3.frac (1882141210271766107889) (101290419530372209006321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 101290419530372209006321 - (1882141210271766107889 : Int) * 1) * (101290419530372209006321 : Int) = (99408278320100442898432 : Int) * 1 * 101290419530372209006321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2)) = N3.frac (99408278320100442898432) (101290419530372209006321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (343711770163579236163733944693203681598117398608289927240841479634460155623028517536249163520031914603620450453349321341256865001142187573223299263481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (101290419530372209006321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (337325044843655458227219494060960331482633523511269083231791127575979681648709121618782778497823056561829600100597864355276342058134365601480312881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (99408278320100442898432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137 : Int) * 101290419530372209006321 * (337325044843655458227219494060960331482633523511269083231791127575979681648709121618782778497823056561829600100597864355276342058134365601480312881152 : Int) = (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137 : Int) * 343711770163579236163733944693203681598117398608289927240841479634460155623028517536249163520031914603620450453349321341256865001142187573223299263481 * (99408278320100442898432 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))) = N3.frac (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137) (337325044843655458227219494060960331482633523511269083231791127575979681648709121618782778497823056561829600100597864355276342058134365601480312881152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (337325044843655458227219494060960331482633523511269083231791127575979681648709121618782778497823056561829600100597864355276342058134365601480312881152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137 : Int) * (168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 : Int) = (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137 : Int) * 1 * 337325044843655458227219494060960331482633523511269083231791127575979681648709121618782778497823056561829600100597864355276342058134365601480312881152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2)))) = N3.frac (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137) (168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G030082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G030082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G030082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G030082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1446580839113 : Int) * 137438953472 - (180822604889 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS003G030082P08LogUp - q11EdgeS003G030082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1446580839112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (180822604889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1446580839112 : Int) = (1 : Int) * 1099511627776 * (180822604889 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G030082P08LogUp - q11EdgeS003G030082P08LogDown) / q11EdgeS003G030082P08LogDown) = N3.frac (1) (1446580839112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((358402106071610036191301001003910940392593528099343254660949882288471278936046240693063446572605553312699117624993057529921418968 : Int) * 168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 - (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137 : Int) * 1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985) * (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) = (17814068154695879488198000480474512283289437950662069614290123244847044139366399917692508933685535618026514033262304047682516668777281570011949998366343 : Int) * 1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 * 168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) = N3.frac (17814068154695879488198000480474512283289437950662069614290123244847044139366399917692508933685535618026514033262304047682516668777281570011949998366343) (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G030082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((17814068154695879488198000480474512283289437950662069614290123244847044139366399917692508933685535618026514033262304047682516668777281570011949998366343 : Int) * 1 + (0 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) * (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) = (17814068154695879488198000480474512283289437950662069614290123244847044139366399917692508933685535618026514033262304047682516668777281570011949998366343 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) + ((q11EdgeS003G030082P08LogK : Rat) * L2.lo)) = N3.frac (17814068154695879488198000480474512283289437950662069614290123244847044139366399917692508933685535618026514033262304047682516668777281570011949998366343) (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((358402106071610036191301001003910940392593528099343254660949882288471278936046240693063446572605553312699117624993057529921418968 : Int) * 168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 + (1928587400197516009254841941593204367826938334958492879147165252845950150929175787681221418551153099823513966551363643750507874834343046137 : Int) * 1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985) * (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) = (17814068156180891786350087807600740578316205313888812132208162761790361384057781533907974290200076110310901920126409801927066674465172633634394143891833 : Int) * 1306431863215837350944417687663006550456215434487844500012161671262498996846539784869705515665946821870685941855268892986954334985 * 168662522421827729113609747030480165741316761755634541615895563787989840824354560809391389248911528280914800050298932177638171029067182800740156440576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) = N3.frac (17814068156180891786350087807600740578316205313888812132208162761790361384057781533907974290200076110310901920126409801927066674465172633634394143891833) (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1446580839112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((17814068156180891786350087807600740578316205313888812132208162761790361384057781533907974290200076110310901920126409801927066674465172633634394143891833 : Int) * 1446580839112 + (1 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) * (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) = (17814068156225780443365802742093232967774417760314757885576608542887047031900478623689483854254302196798390378212887671217909374150493374621642173096313 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 * 1446580839112 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) + ((q11EdgeS003G030082P08LogUp - q11EdgeS003G030082P08LogDown) / q11EdgeS003G030082P08LogDown)) = N3.frac (17814068156225780443365802742093232967774417760314757885576608542887047031900478623689483854254302196798390378212887671217909374150493374621642173096313) (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G030082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((17814068156225780443365802742093232967774417760314757885576608542887047031900478623689483854254302196798390378212887671217909374150493374621642173096313 : Int) * 1 + (0 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) * (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Int) = (17814068156225780443365802742093232967774417760314757885576608542887047031900478623689483854254302196798390378212887671217909374150493374621642173096313 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) + ((q11EdgeS003G030082P08LogUp - q11EdgeS003G030082P08LogDown) / q11EdgeS003G030082P08LogDown)) + ((q11EdgeS003G030082P08LogK : Rat) * L2.hi)) = N3.frac (17814068156225780443365802742093232967774417760314757885576608542887047031900478623689483854254302196798390378212887671217909374150493374621642173096313) (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (301636307352 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 ≤ (17814068154695879488198000480474512283289437950662069614290123244847044139366399917692508933685535618026514033262304047682516668777281570011949998366343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64573221692552839409440539989502750347504949142796911778769883454672174523129253932431028523506736315569331210221466024784306952906040014412638635163648 rfl
  have hInt114 : (17814068154695879488198000480474512283289437950662069614290123244847044139366399917692508933685535618026514033262304047682516668777281570011949998366343 : Int) * 1099511627776 < ((301636307352 : Int)+1) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361849439850836299299212617232113462902004133122386743349908603703914194247251979184656337324202072582866809143622863606388893284825363872321594458111 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) + ((q11EdgeS003G030082P08LogK : Rat) * L2.lo))) = N3.frac (301636307352) 1099511627776 := root129_rdn_cert (301636307352 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((301636307379 : Int)-1) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 < (17814068156225780443365802742093232967774417760314757885576608542887047031900478623689483854254302196798390378212887671217909374150493374621642173096313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58405261802664734879100760687157350010646082345402081881511372670787143454573728076836066911954625230017660901337172358922707823564643562642400616644607 rfl
  have hInt118 : (17814068156225780443365802742093232967774417760314757885576608542887047031900478623689483854254302196798390378212887671217909374150493374621642173096313 : Int) * 1099511627776 ≤ (301636307379 : Int) * 64935071132403675708739752606734863810406953275919298522119792058376088717376505911615684860830938388152198019365088888390695846190865378284960229621760 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6529809329738940829638991919577513799760870930517216640608419387588945262802777834779617948876313158134537118027916529467988022626221815642559612977152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) + ((q11EdgeS003G030082P08LogUp - q11EdgeS003G030082P08LogDown) / q11EdgeS003G030082P08LogDown)) + ((q11EdgeS003G030082P08LogK : Rat) * L2.hi))) = N3.frac (301636307379) 1099511627776 := root129_rup_cert (301636307379 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G030082P08LogPositive.lo = N3.frac (37704538419) (137438953472) := rfl
  have hBridge121 : q11EdgeS003G030082P08LogPositive.hi = N3.frac (301636307379) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (301636307352 : Int) * 137438953472 = (37704538419 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) + ((q11EdgeS003G030082P08LogK : Rat) * L2.lo))) = q11EdgeS003G030082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (301636307379 : Int) * 1099511627776 = (301636307379 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G030082P08LogY * q11EdgeS003G030082P08LogP6) / ((1 : Rat) - (q11EdgeS003G030082P08LogY ^ 2))))) + ((q11EdgeS003G030082P08LogUp - q11EdgeS003G030082P08LogDown) / q11EdgeS003G030082P08LogDown)) + ((q11EdgeS003G030082P08LogK : Rat) * L2.hi))) = q11EdgeS003G030082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G030082P08LogValue : QI := ⟨((37704538419 : Rat) / 137438953472), ((301636307379 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G030082P08LogValue_exact : logI q11EdgeS003G030082P08LogArgument = q11EdgeS003G030082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G030082P08LogArgument q11EdgeS003G030082P08LogK q11EdgeS003G030082P08LogPositive q11EdgeS003G030082P08LogValue q11EdgeS003G030082P08LogK_exact q11EdgeS003G030082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P08LogArgument = N3.frac (131475032180555584843073905990155361) (99931039272867182911115034025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (99931039272867182911115034025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99931039272867182911115034024999999 rfl
  have hInt7 : (0 : Int) * 99931039272867182911115034025000000 < (131475032180555584843073905990155361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131475032180555584843073905990155360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G030082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P08LogPositive.lo = N3.frac (37704538419) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G030082P08LogPositive.hi = N3.frac (301636307379) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G030082P08LogValue.lo = N3.frac (37704538419) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G030082P08LogValue.hi = N3.frac (301636307379) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (37704538419 : Int) * 137438953472 = (37704538419 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G030082P08LogPositive.lo = q11EdgeS003G030082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (301636307379 : Int) * 1099511627776 = (301636307379 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G030082P08LogPositive.hi = q11EdgeS003G030082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G030082P08AtanMagnitude : Rat := ((48226140511603033 : Rat) / 18905112890625000)
def q11EdgeS003G030082P08AtanReduced : Rat := ((18905112890625000 : Rat) / 48226140511603033)
def q11EdgeS003G030082P08AtanRatio : Rat := ((-10415914730353033 : Rat) / 115357393913831066)
def q11EdgeS003G030082P08AtanDown : Rat := ((-49638861331 : Rat) / 549755813888)
def q11EdgeS003G030082P08AtanUp : Rat := ((-99277722661 : Rat) / 1099511627776)
def q11EdgeS003G030082P08AtanIndex : Nat := 2
theorem q11EdgeS003G030082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G030082P08AtanArgument = q11EdgeS003G030082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G030082P08AtanArgument = N3.frac (48226140511603033) (18905112890625000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18905112890625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18905112890624999 rfl
  have hInt5 : (0 : Int) * 18905112890625000 ≤ (48226140511603033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48226140511603033 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G030082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G030082P08AtanMagnitude = N3.frac (48226140511603033) (18905112890625000) := rfl
  have hInt8 : (18905112890625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18905112890625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48226140511603033 : Int) * 18905112890625000 = (48226140511603033 : Int) * 18905112890625000 := rfl
  have hBridge11 : q11EdgeS003G030082P08AtanArgument = q11EdgeS003G030082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G030082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G030082P08AtanMagnitude = q11EdgeS003G030082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G030082P08AtanMagnitude = N3.frac (48226140511603033) (18905112890625000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (18905112890625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18905112890624999 rfl
  have hInt5 : (1 : Int) * 18905112890625000 < (48226140511603033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29321027620978032 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (18905112890625000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 18905112890625000 * (48226140511603033 : Int) = (18905112890625000 : Int) * 1 * (48226140511603033 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G030082P08AtanMagnitude) = N3.frac (18905112890625000) (48226140511603033) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G030082P08AtanReduced = N3.frac (18905112890625000) (48226140511603033) := rfl
  have hInt14 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (18905112890625000 : Int) * 48226140511603033 = (18905112890625000 : Int) * 48226140511603033 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G030082P08AtanMagnitude) = q11EdgeS003G030082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G030082P08AtanIndex_exact : atIdx q11EdgeS003G030082P08AtanReduced = q11EdgeS003G030082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G030082P08AtanReduced = N3.frac (18905112890625000) (48226140511603033) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (48226140511603033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48226140511603032 rfl
  have hInt12 : (1 : Int) * 48226140511603033 ≤ (18905112890625000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103014762613396967 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (48226140511603033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48226140511603032 rfl
  have hInt24 : (3 : Int) * 48226140511603033 ≤ (18905112890625000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6562481590190901 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G030082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (48226140511603033 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48226140511603032 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (18905112890625000 : Int) * 8 < (5 : Int) * 48226140511603033 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89889799433015164 rfl
  have hBridge37 : q11EdgeS003G030082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G030082P08AtanIndex]
theorem q11EdgeS003G030082P08AtanRatio_exact : (q11EdgeS003G030082P08AtanReduced - (q11EdgeS003G030082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G030082P08AtanReduced * ((q11EdgeS003G030082P08AtanIndex : Rat) / 4)) = q11EdgeS003G030082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G030082P08AtanReduced = N3.frac (18905112890625000) (48226140511603033) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G030082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G030082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G030082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (96452281023206066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((18905112890625000 : Int) * 2 - (1 : Int) * 48226140511603033) * (96452281023206066 : Int) = (-10415914730353033 : Int) * 48226140511603033 * 2 := rfl
  have hBridge16 : (q11EdgeS003G030082P08AtanReduced - ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-10415914730353033) (96452281023206066) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18905112890625000 : Int) * (1 : Int) * (48226140511603033 : Int) = (9452556445312500 : Int) * 48226140511603033 * 2 := rfl
  have hBridge22 : (q11EdgeS003G030082P08AtanReduced * ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (9452556445312500) (48226140511603033) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 48226140511603033 + (9452556445312500 : Int) * 1) * (48226140511603033 : Int) = (57678696956915533 : Int) * 1 * 48226140511603033 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G030082P08AtanReduced * ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (57678696956915533) (48226140511603033) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (96452281023206066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48226140511603033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (115357393913831066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57678696956915533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-10415914730353033 : Int) * 48226140511603033 * (115357393913831066 : Int) = (-10415914730353033 : Int) * 96452281023206066 * (57678696956915533 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G030082P08AtanReduced - ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P08AtanReduced * ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-10415914730353033) (115357393913831066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G030082P08AtanRatio = N3.frac (-10415914730353033) (115357393913831066) := rfl
  have hInt35 : (115357393913831066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (115357393913831066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-10415914730353033 : Int) * 115357393913831066 = (-10415914730353033 : Int) * 115357393913831066 := rfl
  have hBridge38 : ((q11EdgeS003G030082P08AtanReduced - ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G030082P08AtanReduced * ((q11EdgeS003G030082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G030082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G030082P08AtanDown_exact : rdn q11EdgeS003G030082P08AtanRatio = q11EdgeS003G030082P08AtanDown := by
  have hBridge1 : q11EdgeS003G030082P08AtanRatio = N3.frac (-10415914730353033) (115357393913831066) := rfl
  have hInt2 : 0 < (115357393913831066 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-99277722662 : Int) * 115357393913831066 ≤ (-10415914730353033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41927867299173084 rfl
  have hInt4 : (-10415914730353033 : Int) * 1099511627776 < ((-99277722662 : Int)+1) * 115357393913831066 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73429526614657981 rfl
  have hBridge5 : (rdn q11EdgeS003G030082P08AtanRatio) = N3.frac (-99277722662) 1099511627776 := root129_rdn_cert (-99277722662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99277722662 : Int) * 549755813888 = (-49638861331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G030082P08AtanRatio) = q11EdgeS003G030082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G030082P08AtanUp_exact : rup q11EdgeS003G030082P08AtanRatio = q11EdgeS003G030082P08AtanUp := by
  have hBridge1 : q11EdgeS003G030082P08AtanRatio = N3.frac (-10415914730353033) (115357393913831066) := rfl
  have hInt2 : 0 < (115357393913831066 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-99277722661 : Int)-1) * 115357393913831066 < (-10415914730353033 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41927867299173083 rfl
  have hInt4 : (-10415914730353033 : Int) * 1099511627776 ≤ (-99277722661 : Int) * 115357393913831066 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73429526614657982 rfl
  have hBridge5 : (rup q11EdgeS003G030082P08AtanRatio) = N3.frac (-99277722661) 1099511627776 := root129_rup_cert (-99277722661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G030082P08AtanUp = N3.frac (-99277722661) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-99277722661 : Int) * 1099511627776 = (-99277722661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G030082P08AtanRatio) = q11EdgeS003G030082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G030082P08AtanH0 : Rat := ((8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G030082P08AtanH1 : Rat := ((9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G030082P08AtanH2 : Rat := ((19020931602686787589684155159808783897200991878374725774945809472176610717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G030082P08AtanH3 : Rat := ((8986081723049226714712924093210322704037854383919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G030082P08AtanH4 : Rat := ((3302369854952086006617935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G030082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G030082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G030082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G030082P08AtanP1 : Rat := ((2464016554238247091561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G030082P08AtanP2 : Rat := ((6071377579560124471154077078225275517416721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G030082P08AtanP3 : Rat := ((14959974863067086785323004942322633921120104435981867178279391481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G030082P08AtanP4 : Rat := ((36861625713585355552541931077535168299975063640275939944346944018789847366613170391841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G030082P08AtanP5 : Rat := ((90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G030082P08AtanP6 : Rat := ((223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G030082P08AtanH6_exact : hsum (-q11EdgeS003G030082P08AtanDown ^ 2) 6 0 = q11EdgeS003G030082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge8 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (-2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G030082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G030082P08AtanH5_exact : hsum (-q11EdgeS003G030082P08AtanDown ^ 2) 5 1 = q11EdgeS003G030082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge8 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (-2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2464016554238247091561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH6)) = q11EdgeS003G030082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P08AtanDown ^ 2) 5 0 q11EdgeS003G030082P08AtanH6 q11EdgeS003G030082P08AtanH5 q11EdgeS003G030082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fcd987b6cce4b218 : q11EdgeS003G030082P08AtanH4 = N3.frac (3302369854952086006617935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanH4_exact : hsum (-q11EdgeS003G030082P08AtanDown ^ 2) 4 2 = q11EdgeS003G030082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge8 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (-2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P08AtanH4 = N3.frac (3302369854952086006617935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcd987b6cce4b218
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2464016554238247091561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2464016554238247091561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH5) = N3.frac (-2464016554238247091561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2464016554238247091561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3302369854952086006617935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH5)) = N3.frac (3302369854952086006617935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3302369854952086006617935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3302369854952086006617935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH5)) = q11EdgeS003G030082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P08AtanDown ^ 2) 4 1 q11EdgeS003G030082P08AtanH5 q11EdgeS003G030082P08AtanH4 q11EdgeS003G030082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b25b33d9a17d5e37 : q11EdgeS003G030082P08AtanH3 = N3.frac (8986081723049226714712924093210322704037854383919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanH3_exact : hsum (-q11EdgeS003G030082P08AtanDown ^ 2) 3 3 = q11EdgeS003G030082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge8 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (-2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P08AtanH3 = N3.frac (8986081723049226714712924093210322704037854383919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b25b33d9a17d5e37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P08AtanH4 = N3.frac (3302369854952086006617935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fcd987b6cce4b218
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2464016554238247091561 : Int) * (3302369854952086006617935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-8137093990819298810339401317382640011889746535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH4) = N3.frac (-8137093990819298810339401317382640011889746535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-8137093990819298810339401317382640011889746535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8986081723049226714712924093210322704037854383919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH4)) = N3.frac (8986081723049226714712924093210322704037854383919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8986081723049226714712924093210322704037854383919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8986081723049226714712924093210322704037854383919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH4)) = q11EdgeS003G030082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P08AtanDown ^ 2) 3 2 q11EdgeS003G030082P08AtanH4 q11EdgeS003G030082P08AtanH3 q11EdgeS003G030082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ac461db2191f244 : q11EdgeS003G030082P08AtanH2 = N3.frac (19020931602686787589684155159808783897200991878374725774945809472176610717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanH2_exact : hsum (-q11EdgeS003G030082P08AtanDown ^ 2) 2 4 = q11EdgeS003G030082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge8 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (-2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P08AtanH2 = N3.frac (19020931602686787589684155159808783897200991878374725774945809472176610717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ac461db2191f244
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P08AtanH3 = N3.frac (8986081723049226714712924093210322704037854383919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_b25b33d9a17d5e37
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2464016554238247091561 : Int) * (8986081723049226714712924093210322704037854383919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-22141854123331045816997618084626131398696438496317151192941535239007559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH3) = N3.frac (-22141854123331045816997618084626131398696438496317151192941535239007559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-22141854123331045816997618084626131398696438496317151192941535239007559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19020931602686787589684155159808783897200991878374725774945809472176610717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH3)) = N3.frac (19020931602686787589684155159808783897200991878374725774945809472176610717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19020931602686787589684155159808783897200991878374725774945809472176610717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19020931602686787589684155159808783897200991878374725774945809472176610717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH3)) = q11EdgeS003G030082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P08AtanDown ^ 2) 2 3 q11EdgeS003G030082P08AtanH3 q11EdgeS003G030082P08AtanH2 q11EdgeS003G030082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e622ab1a8f16f85a : q11EdgeS003G030082P08AtanH1 = N3.frac (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanH1_exact : hsum (-q11EdgeS003G030082P08AtanDown ^ 2) 1 5 = q11EdgeS003G030082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge8 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (-2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P08AtanH1 = N3.frac (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e622ab1a8f16f85a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P08AtanH2 = N3.frac (19020931602686787589684155159808783897200991878374725774945809472176610717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9ac461db2191f244
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2464016554238247091561 : Int) * (19020931602686787589684155159808783897200991878374725774945809472176610717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-46867890346053677131184355501757798410741772177943386048344113659944952167432731273455752859237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH2) = N3.frac (-46867890346053677131184355501757798410741772177943386048344113659944952167432731273455752859237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-46867890346053677131184355501757798410741772177943386048344113659944952167432731273455752859237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH2)) = N3.frac (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH2)) = q11EdgeS003G030082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P08AtanDown ^ 2) 1 4 q11EdgeS003G030082P08AtanH2 q11EdgeS003G030082P08AtanH1 q11EdgeS003G030082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_68d2e48df5153026 : q11EdgeS003G030082P08AtanH0 = N3.frac (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanH0_exact : hsum (-q11EdgeS003G030082P08AtanDown ^ 2) 0 6 = q11EdgeS003G030082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge8 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (-2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G030082P08AtanH0 = N3.frac (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68d2e48df5153026
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G030082P08AtanH1 = N3.frac (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e622ab1a8f16f85a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2464016554238247091561 : Int) * (9590104869375239858674479982880401156144429022048361103361160015381710451256941625275455225311643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-23630177155021413242388173890634900583475980571965544786207624894105906455767732810335789683987521693849000894580344723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH1) = N3.frac (-23630177155021413242388173890634900583475980571965544786207624894105906455767732810335789683987521693849000894580344723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-23630177155021413242388173890634900583475980571965544786207624894105906455767732810335789683987521693849000894580344723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH1)) = N3.frac (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G030082P08AtanDown ^ 2)) * q11EdgeS003G030082P08AtanH1)) = q11EdgeS003G030082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G030082P08AtanDown ^ 2) 0 5 q11EdgeS003G030082P08AtanH1 q11EdgeS003G030082P08AtanH0 q11EdgeS003G030082P08AtanH1_exact hBridge33
theorem q11EdgeS003G030082P08AtanP0_exact : (q11EdgeS003G030082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G030082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G030082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e7758fd3b85c7f5 : q11EdgeS003G030082P08AtanP1 = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanP1_exact : (q11EdgeS003G030082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G030082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G030082P08AtanP1 = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4e7758fd3b85c7f5
  have hBridge2 : q11EdgeS003G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge10 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2464016554238247091561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08AtanP0 * (q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2464016554238247091561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2464016554238247091561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P08AtanP0 * (q11EdgeS003G030082P08AtanDown ^ 2)) = q11EdgeS003G030082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08AtanDown ^ 2) 0 q11EdgeS003G030082P08AtanP0 q11EdgeS003G030082P08AtanP1 q11EdgeS003G030082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8dd82c78e31bf25 : q11EdgeS003G030082P08AtanP2 = N3.frac (6071377579560124471154077078225275517416721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanP2_exact : (q11EdgeS003G030082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G030082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G030082P08AtanP2 = N3.frac (6071377579560124471154077078225275517416721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8dd82c78e31bf25
  have hBridge2 : q11EdgeS003G030082P08AtanP1 = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4e7758fd3b85c7f5
  have hBridge3 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge10 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2464016554238247091561 : Int) * (2464016554238247091561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6071377579560124471154077078225275517416721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08AtanP1 * (q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (6071377579560124471154077078225275517416721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6071377579560124471154077078225275517416721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6071377579560124471154077078225275517416721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P08AtanP1 * (q11EdgeS003G030082P08AtanDown ^ 2)) = q11EdgeS003G030082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08AtanDown ^ 2) 1 q11EdgeS003G030082P08AtanP1 q11EdgeS003G030082P08AtanP2 q11EdgeS003G030082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_587d8f41c8cacd67 : q11EdgeS003G030082P08AtanP3 = N3.frac (14959974863067086785323004942322633921120104435981867178279391481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanP3_exact : (q11EdgeS003G030082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G030082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G030082P08AtanP3 = N3.frac (14959974863067086785323004942322633921120104435981867178279391481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_587d8f41c8cacd67
  have hBridge2 : q11EdgeS003G030082P08AtanP2 = N3.frac (6071377579560124471154077078225275517416721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8dd82c78e31bf25
  have hBridge3 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge10 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6071377579560124471154077078225275517416721 : Int) * (2464016554238247091561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (14959974863067086785323004942322633921120104435981867178279391481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08AtanP2 * (q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (14959974863067086785323004942322633921120104435981867178279391481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14959974863067086785323004942322633921120104435981867178279391481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (14959974863067086785323004942322633921120104435981867178279391481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P08AtanP2 * (q11EdgeS003G030082P08AtanDown ^ 2)) = q11EdgeS003G030082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08AtanDown ^ 2) 2 q11EdgeS003G030082P08AtanP2 q11EdgeS003G030082P08AtanP3 q11EdgeS003G030082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_25aad6e0ac4d3476 : q11EdgeS003G030082P08AtanP4 = N3.frac (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanP4_exact : (q11EdgeS003G030082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G030082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G030082P08AtanP4 = N3.frac (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25aad6e0ac4d3476
  have hBridge2 : q11EdgeS003G030082P08AtanP3 = N3.frac (14959974863067086785323004942322633921120104435981867178279391481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_587d8f41c8cacd67
  have hBridge3 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge10 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14959974863067086785323004942322633921120104435981867178279391481 : Int) * (2464016554238247091561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08AtanP3 * (q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P08AtanP3 * (q11EdgeS003G030082P08AtanDown ^ 2)) = q11EdgeS003G030082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08AtanDown ^ 2) 3 q11EdgeS003G030082P08AtanP3 q11EdgeS003G030082P08AtanP4 q11EdgeS003G030082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f35783c92d27cc8 : q11EdgeS003G030082P08AtanP5 = N3.frac (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanP5_exact : (q11EdgeS003G030082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G030082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G030082P08AtanP5 = N3.frac (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f35783c92d27cc8
  have hBridge2 : q11EdgeS003G030082P08AtanP4 = N3.frac (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_25aad6e0ac4d3476
  have hBridge3 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge10 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36861625713585355552541931077535168299975063640275939944346944018789847366613170391841 : Int) * (2464016554238247091561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08AtanP4 * (q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P08AtanP4 * (q11EdgeS003G030082P08AtanDown ^ 2)) = q11EdgeS003G030082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08AtanDown ^ 2) 4 q11EdgeS003G030082P08AtanP4 q11EdgeS003G030082P08AtanP5 q11EdgeS003G030082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1d9b61825b78602 : q11EdgeS003G030082P08AtanP6 = N3.frac (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanP6_exact : (q11EdgeS003G030082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G030082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G030082P08AtanP6 = N3.frac (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1d9b61825b78602
  have hBridge2 : q11EdgeS003G030082P08AtanP5 = N3.frac (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_2f35783c92d27cc8
  have hBridge3 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-49638861331 : Int) * (-49638861331 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2464016554238247091561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G030082P08AtanDown ^ 2) = (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanDown) := pow_two q11EdgeS003G030082P08AtanDown
  have hBridge10 : (q11EdgeS003G030082P08AtanDown ^ 2) = N3.frac (2464016554238247091561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90827655974408553889911017120088909408035867229005120851902332612835634574463324829889593276727436974353801 : Int) * (2464016554238247091561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G030082P08AtanP5 * (q11EdgeS003G030082P08AtanDown ^ 2)) = N3.frac (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G030082P08AtanP5 * (q11EdgeS003G030082P08AtanDown ^ 2)) = q11EdgeS003G030082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G030082P08AtanDown ^ 2) 5 q11EdgeS003G030082P08AtanP5 q11EdgeS003G030082P08AtanP6 q11EdgeS003G030082P08AtanP5_exact hBridge19
def q11EdgeS003G030082P08AtanSeries : QI := ⟨((-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899 : Rat) / (45045 * 2 ^ 507)), ((-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G030082P08AtanShifted : QI := ⟨((672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589 : Rat) / (4295825958251953125 * 2 ^ 507)), ((134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G030082P08AtanPositive : QI := ⟨((430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353 : Rat) / (859165191650390625 * 2 ^ 507)), ((2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G030082P08AtanValue : QI := ⟨((658166064139 : Rat) / 549755813888), ((164541516035 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_da475d4577433c56 : q11EdgeS003G030082P08AtanSeries.lo = N3.frac (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a8c50799452b50e : q11EdgeS003G030082P08AtanSeries.hi = N3.frac (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanSeries_exact : atser q11EdgeS003G030082P08AtanRatio = q11EdgeS003G030082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G030082P08AtanRatio q11EdgeS003G030082P08AtanDown q11EdgeS003G030082P08AtanUp q11EdgeS003G030082P08AtanH0 q11EdgeS003G030082P08AtanP6 q11EdgeS003G030082P08AtanSeries
    q11EdgeS003G030082P08AtanDown_exact q11EdgeS003G030082P08AtanUp_exact q11EdgeS003G030082P08AtanH0_exact q11EdgeS003G030082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P08AtanDown = N3.frac (-49638861331) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G030082P08AtanUp = N3.frac (-99277722661) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G030082P08AtanH0 = N3.frac (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_68d2e48df5153026
  have hBridge7 : q11EdgeS003G030082P08AtanP6 = N3.frac (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b1d9b61825b78602
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-49638861331 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49638861330 rfl
  have hBridge11 : q11EdgeS003G030082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-49638861331 : Int) * (8714158716957418296872611758717212896831007000046451908298005920431425353591453692376891894999291370811428822235859171437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-432560916167374165070221766062763761428599165816396136834565044108112542821603812662604468564647636698973416256942462786605799002647 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanH0) = N3.frac (-432560916167374165070221766062763761428599165816396136834565044108112542821603812662604468564647636698973416256942462786605799002647) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G030082P08AtanDown) = N3.frac (49638861331) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-49638861331) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (49638861331 : Int) * (223800847903599102013147763182307711543159178410211682298738752331782121831612105841032892849366698329720970804091480835655373361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (11109219254846977880646764755419399765862826478764386731983320243193285649704341054023926897959495009558328585666996584639541078771710403491 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G030082P08AtanDown) * q11EdgeS003G030082P08AtanP6) = N3.frac (11109219254846977880646764755419399765862826478764386731983320243193285649704341054023926897959495009558328585666996584639541078771710403491) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (11109219254846977880646764755419399765862826478764386731983320243193285649704341054023926897959495009558328585666996584639541078771710403491 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (11109219254846977880646764755419399765862826478764386731983320243193285649704341054023926897959495009558328585666996584639541078771710403491 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G030082P08AtanDown) * q11EdgeS003G030082P08AtanP6) / (13 : Rat)) = N3.frac (11109219254846977880646764755419399765862826478764386731983320243193285649704341054023926897959495009558328585666996584639541078771710403491) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-432560916167374165070221766062763761428599165816396136834565044108112542821603812662604468564647636698973416256942462786605799002647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (11109219254846977880646764755419399765862826478764386731983320243193285649704341054023926897959495009558328585666996584639541078771710403491 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanH0) - (((-q11EdgeS003G030082P08AtanDown) * q11EdgeS003G030082P08AtanP6) / (13 : Rat))) = N3.frac (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-432560916167374165070221766062763761428599165816396136834565044108112542821603812662604468564647636698973416256942462786605799002647 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (11109219254846977880646764755419399765862826478764386731983320243193285649704341054023926897959495009558328585666996584639541078771710403491 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1699535695360379072183725679305816529458011113915224159771154447852461588626260101959484734672003815125775051049626007157382735489303097422117835978683459269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanH0) + (((-q11EdgeS003G030082P08AtanDown) * q11EdgeS003G030082P08AtanP6) / (13 : Rat))) = N3.frac (-1699535695360379072183725679305816529458011113915224159771154447852461588626260101959484734672003815125775051049626007157382735489303097422117835978683459269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-99277722661 : Int) * 549755813888 - (-49638861331 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G030082P08AtanUp - q11EdgeS003G030082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-1699535695360379072183725679305816529458011113915224159771154447852461588626260101959484734672003815125775051049626007157382735489303097422117835978683459269 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanH0) + (((-q11EdgeS003G030082P08AtanDown) * q11EdgeS003G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P08AtanUp - q11EdgeS003G030082P08AtanDown)) = N3.frac (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G030082P08AtanSeries.lo = N3.frac (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da475d4577433c56
  have hBridge53 : q11EdgeS003G030082P08AtanSeries.hi = N3.frac (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a8c50799452b50e
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanH0) - (((-q11EdgeS003G030082P08AtanDown) * q11EdgeS003G030082P08AtanP6) / (13 : Rat))) = q11EdgeS003G030082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G030082P08AtanDown * q11EdgeS003G030082P08AtanH0) + (((-q11EdgeS003G030082P08AtanDown) * q11EdgeS003G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G030082P08AtanUp - q11EdgeS003G030082P08AtanDown)) = q11EdgeS003G030082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cd728947a013b497 : q11EdgeS003G030082P08AtanShifted.lo = N3.frac (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a6264d1b89c6fd1 : q11EdgeS003G030082P08AtanShifted.hi = N3.frac (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanShifted_exact : atanS q11EdgeS003G030082P08AtanReduced = q11EdgeS003G030082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G030082P08AtanReduced q11EdgeS003G030082P08AtanRatio q11EdgeS003G030082P08AtanIndex q11EdgeS003G030082P08AtanSeries q11EdgeS003G030082P08AtanShifted
    q11EdgeS003G030082P08AtanIndex_exact q11EdgeS003G030082P08AtanRatio_exact q11EdgeS003G030082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G030082P08AtanSeries.lo = N3.frac (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_da475d4577433c56
  have hBridge9 : q11EdgeS003G030082P08AtanSeries.hi = N3.frac (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a8c50799452b50e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1699535695360456059073161768862529411537766170355601589158652285052514233035545431429037185755508200939177910350042246374481407775634649441793723931779651899 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G030082P08AtanSeries.lo) = N3.frac (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-1699535695343213646958019640479817500256835189080941249207635938881459302829589585605097974130216804821515408002641826967885206030278994142763155703827277509 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G030082P08AtanSeries.hi) = N3.frac (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G030082P08AtanShifted.lo = N3.frac (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd728947a013b497
  have hBridge21 : q11EdgeS003G030082P08AtanShifted.hi = N3.frac (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a6264d1b89c6fd1
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G030082P08AtanSeries.lo) = q11EdgeS003G030082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G030082P08AtanSeries.hi) = q11EdgeS003G030082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G030082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f8576f6e8e6f3cce : q11EdgeS003G030082P08AtanPositive.lo = N3.frac (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_be118dfd328b0b48 : q11EdgeS003G030082P08AtanPositive.hi = N3.frac (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G030082P08AtanPositive_exact : atanP q11EdgeS003G030082P08AtanMagnitude = q11EdgeS003G030082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G030082P08AtanMagnitude q11EdgeS003G030082P08AtanReduced q11EdgeS003G030082P08AtanShifted q11EdgeS003G030082P08AtanPositive
    q11EdgeS003G030082P08AtanReduced_exact q11EdgeS003G030082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P08AtanMagnitude = N3.frac (48226140511603033) (18905112890625000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18905112890625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18905112890624999 rfl
  have hInt7 : (1 : Int) * 18905112890625000 < (48226140511603033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29321027620978032 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G030082P08AtanShifted.lo = N3.frac (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd728947a013b497
  have hBridge24 : q11EdgeS003G030082P08AtanShifted.hi = N3.frac (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6a6264d1b89c6fd1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (134490140767516995043257413686523717272407636667044408108079965847913244128159041853785462252958860873887407549720755111945969243030188649119579136463578405231207281929743 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P08AtanShifted.hi) = N3.frac (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (672450703835940610655776841895477247038099982394036943986702150462400980215059065406922728285282126665653404925143251519533379945349710330286781111981132596810794911537589 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P08AtanShifted.lo) = N3.frac (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G030082P08AtanPositive.lo = N3.frac (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8576f6e8e6f3cce
  have hBridge46 : q11EdgeS003G030082P08AtanPositive.hi = N3.frac (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be118dfd328b0b48
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G030082P08AtanShifted.hi) = q11EdgeS003G030082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G030082P08AtanShifted.lo) = q11EdgeS003G030082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G030082P08AtanValue_exact : atanI q11EdgeS003G030082P08AtanArgument = q11EdgeS003G030082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G030082P08AtanArgument q11EdgeS003G030082P08AtanMagnitude q11EdgeS003G030082P08AtanPositive q11EdgeS003G030082P08AtanValue
    q11EdgeS003G030082P08AtanMagnitude_exact q11EdgeS003G030082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P08AtanArgument = N3.frac (48226140511603033) (18905112890625000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (18905112890625000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18905112890624999 rfl
  have hInt7 : (0 : Int) * 18905112890625000 ≤ (48226140511603033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48226140511603033 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G030082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G030082P08AtanPositive.lo = N3.frac (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f8576f6e8e6f3cce
  have hBridge10 : q11EdgeS003G030082P08AtanPositive.hi = N3.frac (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_be118dfd328b0b48
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1316332128278 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 145593469339181777607353944380337144527971416744317475299304501555770819164414777902791891915795408536189303766661483484685802719800008317634551091817913553964986875772928 rfl
  have hInt13 : (430973066714428730786160765704721362242471094141840517621602219861867448112678400836854331392057920168267788397492455200803767462529676961405415296608075504521842516218353 : Int) * 1099511627776 < ((1316332128278 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 214391589090216929752861216492707786652689327796722205956249355074820847971934258534505230420191780816500370760989745515827359685252256160117361811657286446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS003G030082P08AtanPositive.lo) = N3.frac (1316332128278) 1099511627776 := root129_rdn_cert (1316332128278 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1316332128280 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 736040019027875319401145706944022834235837550385106373331042053370997949538708223779689753172299544182328828635921950665231764268201372277525954647213616577758799956279295 rfl
  have hInt17 : (2154865333573788018500313681521483118220299050672213807941225296700028473020516994462041031618210504456055002869322479778032545445640898447351020113503443563898251901789771 : Int) * 1099511627776 ≤ (1316332128280 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1063885273119118217399930097421201821667466172320092032946727229781960386143036958406795858507636402581119544002334194337334047757059950111233609870162383422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS003G030082P08AtanPositive.hi) = N3.frac (1316332128280) 1099511627776 := root129_rup_cert (1316332128280 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G030082P08AtanValue.lo = N3.frac (658166064139) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G030082P08AtanValue.hi = N3.frac (164541516035) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1316332128278 : Int) * 549755813888 = (658166064139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G030082P08AtanPositive.lo) = q11EdgeS003G030082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1316332128280 : Int) * 137438953472 = (164541516035 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G030082P08AtanPositive.hi) = q11EdgeS003G030082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G030082P08 : EV := ⟨⟨((-57757147919 : Rat) / 137438953472), ((-57757147917 : Rat) / 137438953472)⟩, ⟨((37704538419 : Rat) / 274877906944), ((301636307379 : Rat) / 2199023255552)⟩, ⟨((658166064139 : Rat) / 549755813888), ((164541516035 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G030082P08AtU_exact : edge q11EdgeS003G030082P08U q11EdgeS003G030082Y = q11EdgeS003G030082P08 := by
  refine q11Edge082_exact q11EdgeS003G030082P08U q11EdgeS003G030082Y q11EdgeS003G030082P08LogArgument q11EdgeS003G030082P08AtanArgument q11EdgeS003G030082P08LogValue q11EdgeS003G030082P08AtanValue q11EdgeS003G030082P08
    q11EdgeS003G030082P08LogArgument_exact q11EdgeS003G030082P08AtanArgument_exact q11EdgeS003G030082P08LogValue_exact q11EdgeS003G030082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G030082P08U = N3.frac (337582983581221231) (316118710728845000) := rfl
  have hBridge5 : q11EdgeS003G030082Y = N3.frac (26467158046875) (63223742145769) := rfl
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
  have hInt17 : 0 < (316118710728845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 316118710728844999 rfl
  have hInt18 : (0 : Int) * 316118710728845000 ≤ (337582983581221231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 337582983581221231 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G030082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (63223742145769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63223742145768 rfl
  have hInt22 : (0 : Int) * 63223742145769 ≤ (26467158046875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26467158046875 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G030082P08LogValue.lo = N3.frac (37704538419) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G030082P08LogValue.hi = N3.frac (301636307379) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (37704538419 : Int) * (274877906944 : Int) = (37704538419 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.lo) = N3.frac (37704538419) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (301636307379 : Int) * (2199023255552 : Int) = (301636307379 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.hi) = N3.frac (301636307379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G030082P08AtanValue.lo = N3.frac (658166064139) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G030082P08AtanValue.hi = N3.frac (164541516035) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((37704538419 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-237173368525 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.lo) - (1 : Rat)) = N3.frac (-237173368525) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3475761982039228413063987200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (337582983581221231 : Int) * (-237173368525 : Int) * (3475761982039228413063987200 : Int) = (-3202627734907120291580686171 : Int) * 316118710728845000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.lo) - (1 : Rat))) = N3.frac (-3202627734907120291580686171) (3475761982039228413063987200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (26467158046875 : Int) * (658166064139 : Int) * (34757619820392284130639872 : Int) = (17419785240656581218515625 : Int) * 63223742145769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.lo) = N3.frac (17419785240656581218515625) (34757619820392284130639872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3475761982039228413063987200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (34757619820392284130639872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3475761982039228413063987200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3202627734907120291580686171 : Int) * 34757619820392284130639872 + (17419785240656581218515625 : Int) * 3475761982039228413063987200) * (3475761982039228413063987200 : Int) = (-1460649210841462169729123671 : Int) * 3475761982039228413063987200 * 34757619820392284130639872 := rfl
  have hBridge57 : ((q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.lo)) = N3.frac (-1460649210841462169729123671) (3475761982039228413063987200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((301636307379 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1897386948173 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1897386948173) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (316118710728845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (337582983581221231 : Int) * (-1897386948173 : Int) * (695152396407845682612797440000 : Int) = (-640525546972309317759444260963 : Int) * 316118710728845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.hi) - (1 : Rat))) = N3.frac (-640525546972309317759444260963) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (63223742145769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (26467158046875 : Int) * (164541516035 : Int) * (8689404955098071032659968 : Int) = (4354946310170762094140625 : Int) * 63223742145769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.hi) = N3.frac (4354946310170762094140625) (8689404955098071032659968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8689404955098071032659968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (695152396407845682612797440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-640525546972309317759444260963 : Int) * 8689404955098071032659968 + (4354946310170762094140625 : Int) * 695152396407845682612797440000) * (695152396407845682612797440000 : Int) = (-292129842158648350228194260963 : Int) * 695152396407845682612797440000 * 8689404955098071032659968 := rfl
  have hBridge77 : ((q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.hi)) = N3.frac (-292129842158648350228194260963) (695152396407845682612797440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3475761982039228413063987200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-462057183352 : Int) * 3475761982039228413063987200 ≤ (-1460649210841462169729123671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 984796800921165283358408704 rfl
  have hInt80 : (-1460649210841462169729123671 : Int) * 1099511627776 < ((-462057183352 : Int)+1) * 3475761982039228413063987200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2490965181118063129705578495 rfl
  have hBridge81 : (rdn ((q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.lo))) = N3.frac (-462057183352) 1099511627776 := root129_rdn_cert (-462057183352 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (695152396407845682612797440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-462057183336 : Int)-1) * 695152396407845682612797440000 < (-292129842158648350228194260963 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373455600846446995954793971711 rfl
  have hInt84 : (-292129842158648350228194260963 : Int) * 1099511627776 ≤ (-462057183336 : Int) * 695152396407845682612797440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 321696795561398686658003468288 rfl
  have hBridge85 : (rup ((q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.hi))) = N3.frac (-462057183336) 1099511627776 := root129_rup_cert (-462057183336 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G030082P08.g.lo = N3.frac (-57757147919) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-462057183352 : Int) * 137438953472 = (-57757147919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.lo))) = q11EdgeS003G030082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G030082P08.g.hi = N3.frac (-57757147917) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-462057183336 : Int) * 137438953472 = (-57757147917 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G030082Y * q11EdgeS003G030082P08AtanValue.hi))) = q11EdgeS003G030082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G030082P08.l.lo = N3.frac (37704538419) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (37704538419 : Int) * 274877906944 = (37704538419 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.lo) = q11EdgeS003G030082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G030082P08.l.hi = N3.frac (301636307379) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (301636307379 : Int) * 2199023255552 = (301636307379 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G030082P08LogValue.hi) = q11EdgeS003G030082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G030082P08.a.lo = N3.frac (658166064139) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (658166064139 : Int) * 549755813888 = (658166064139 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G030082P08AtanValue.lo = q11EdgeS003G030082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G030082P08.a.hi = N3.frac (164541516035) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (164541516035 : Int) * 137438953472 = (164541516035 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G030082P08AtanValue.hi = q11EdgeS003G030082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G030082P08_exact : edge (q11EdgeS003G030082X - pinnedEdge 8) q11EdgeS003G030082Y = q11EdgeS003G030082P08 := by
  rw [q11EdgeS003G030082P08U_exact]
  exact q11EdgeS003G030082P08AtU_exact

end Li2Lean.P0.Q11Data
end
