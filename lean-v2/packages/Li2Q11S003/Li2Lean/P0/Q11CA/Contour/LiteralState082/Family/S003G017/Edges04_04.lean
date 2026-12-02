/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082P04U : Rat := ((8208240784567376452859 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082P04LogArgument : Rat := ((69523632138745086128501410442170861049273881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082P04AtanArgument : Rat := ((8208240784567376452859 : Rat) / 1465747372950000000000)
theorem q11EdgeS003G017082P04U_exact : q11EdgeS003G017082X - pinnedEdge 4 = q11EdgeS003G017082P04U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019693141348611356609 : Int) * 32 - (24 : Int) * 5081936475708313205000) * (5081936475708313205000 : Int) = (8208240784567376452859 : Int) * 5081936475708313205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G017082X - pinnedEdge 4) = N3.frac (8208240784567376452859) (5081936475708313205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G017082P04U = N3.frac (8208240784567376452859) (5081936475708313205000) := rfl
  have hInt9 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8208240784567376452859 : Int) * 5081936475708313205000 = (8208240784567376452859 : Int) * 5081936475708313205000 := rfl
  have hBridge12 : (q11EdgeS003G017082X - pinnedEdge 4) = q11EdgeS003G017082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G017082P04LogArgument_exact : q11EdgeS003G017082P04U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082P04LogArgument := by
  have hBridge1 : q11EdgeS003G017082P04U = N3.frac (8208240784567376452859) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8208240784567376452859 : Int) * (8208240784567376452859 : Int) * (25826078343134631049929012346377372025000000 : Int) = (67375216777435259736798910442170861049273881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082P04U * q11EdgeS003G017082P04U) = N3.frac (67375216777435259736798910442170861049273881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04U ^ 2) = (q11EdgeS003G017082P04U * q11EdgeS003G017082P04U) := pow_two q11EdgeS003G017082P04U
  have hBridge8 : (q11EdgeS003G017082P04U ^ 2) = N3.frac (67375216777435259736798910442170861049273881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((67375216777435259736798910442170861049273881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (69523632138745086128501410442170861049273881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082P04U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (69523632138745086128501410442170861049273881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082P04LogArgument = N3.frac (69523632138745086128501410442170861049273881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69523632138745086128501410442170861049273881 : Int) * 25826078343134631049929012346377372025000000 = (69523632138745086128501410442170861049273881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082P04U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082P04AtanArgument_exact : q11EdgeS003G017082P04U / q11EdgeS003G017082Y = q11EdgeS003G017082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G017082P04U = N3.frac (8208240784567376452859) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8208240784567376452859 : Int) * 1016387295141662641 * (1465747372950000000000 : Int) = (8208240784567376452859 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082P04U / q11EdgeS003G017082Y) = N3.frac (8208240784567376452859) (1465747372950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082P04AtanArgument = N3.frac (8208240784567376452859) (1465747372950000000000) := rfl
  have hInt10 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8208240784567376452859 : Int) * 1465747372950000000000 = (8208240784567376452859 : Int) * 1465747372950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082P04U / q11EdgeS003G017082Y) = q11EdgeS003G017082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082P04LogK : Int := 2
def q11EdgeS003G017082P04LogDown : Rat := ((739969508011 : Rat) / 1099511627776)
def q11EdgeS003G017082P04LogUp : Rat := ((184992377003 : Rat) / 274877906944)
def q11EdgeS003G017082P04LogY : Rat := ((-359542119765 : Rat) / 1839481135787)
theorem q11EdgeS003G017082P04LogK_exact : logRed q11EdgeS003G017082P04LogArgument = q11EdgeS003G017082P04LogK := by
  have hBridge1 : q11EdgeS003G017082P04LogArgument = N3.frac (69523632138745086128501410442170861049273881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7275652236875637271730663744382495667468521 : Int) * 69523632138745086128501410442170861049273881 + (-19586007715354305850948723794372605214232499 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082P04LogArgument.num = (69523632138745086128501410442170861049273881 : Int) ∧ q11EdgeS003G017082P04LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (7275652236875637271730663744382495667468521) (-19586007715354305850948723794372605214232499) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69523632138745086128501410442170861049273881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69523632138745086128501410442170861049273881 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69523632138745086128501410442170861049273881 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (51652156686269262099858024692754744050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69523632138745086128501410442170861049273881 : Int) * 1 * (51652156686269262099858024692754744050000000 : Int) = (69523632138745086128501410442170861049273881 : Int) * 25826078343134631049929012346377372025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082P04LogArgument / pow2z (1 : Int)) = N3.frac (69523632138745086128501410442170861049273881) (51652156686269262099858024692754744050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (51652156686269262099858024692754744050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51652156686269262099858024692754744049999999 rfl
  have hInt41 : (4 : Int) * 51652156686269262099858024692754744050000000 < (69523632138745086128501410442170861049273881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962269671158209986072132555493606947821642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G017082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G017082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69523632138745086128501410442170861049273881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G017082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G017082P04LogDown_exact : rdn (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK) = q11EdgeS003G017082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogArgument = N3.frac (69523632138745086128501410442170861049273881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69523632138745086128501410442170861049273881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (69523632138745086128501410442170861049273881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK) = N3.frac (69523632138745086128501410442170861049273881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103304313372538524199716049385509488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (739969508011 : Int) * 103304313372538524199716049385509488100000000 ≤ (69523632138745086128501410442170861049273881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79938016862001133087132565473181072050918656 rfl
  have hInt18 : (69523632138745086128501410442170861049273881 : Int) * 1099511627776 < ((739969508011 : Int)+1) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23366296510537391112583483912328416049081343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK)) = N3.frac (739969508011) 1099511627776 := root129_rdn_cert (739969508011 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P04LogDown = N3.frac (739969508011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (739969508011 : Int) * 1099511627776 = (739969508011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK)) = q11EdgeS003G017082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P04LogUp_exact : rup (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK) = q11EdgeS003G017082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G017082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G017082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogArgument = N3.frac (69523632138745086128501410442170861049273881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69523632138745086128501410442170861049273881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (69523632138745086128501410442170861049273881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK) = N3.frac (69523632138745086128501410442170861049273881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (103304313372538524199716049385509488100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((739969508012 : Int)-1) * 103304313372538524199716049385509488100000000 < (69523632138745086128501410442170861049273881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79938016862001133087132565473181072050918655 rfl
  have hInt18 : (69523632138745086128501410442170861049273881 : Int) * 1099511627776 ≤ (739969508012 : Int) * 103304313372538524199716049385509488100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23366296510537391112583483912328416049081344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK)) = N3.frac (739969508012) 1099511627776 := root129_rup_cert (739969508012 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082P04LogUp = N3.frac (184992377003) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (739969508012 : Int) * 274877906944 = (184992377003 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082P04LogArgument / pow2z q11EdgeS003G017082P04LogK)) = q11EdgeS003G017082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082P04LogY_exact : logCoordinate q11EdgeS003G017082P04LogDown = q11EdgeS003G017082P04LogY := by
  have hBridge1 : q11EdgeS003G017082P04LogDown = N3.frac (739969508011) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((739969508011 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-359542119765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082P04LogDown - (1 : Rat)) = N3.frac (-359542119765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((739969508011 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1839481135787 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082P04LogDown + (1 : Rat)) = N3.frac (1839481135787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-359542119765 : Int) * 1099511627776 * (1839481135787 : Int) = (-359542119765 : Int) * 1099511627776 * (1839481135787 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082P04LogDown - (1 : Rat)) / (q11EdgeS003G017082P04LogDown + (1 : Rat))) = N3.frac (-359542119765) (1839481135787) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082P04LogDown = ((q11EdgeS003G017082P04LogDown - (1 : Rat)) / (q11EdgeS003G017082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082P04LogDown = N3.frac (-359542119765) (1839481135787) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt23 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-359542119765 : Int) * 1839481135787 = (-359542119765 : Int) * 1839481135787 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082P04LogDown = q11EdgeS003G017082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082P04LogH0 : Rat := ((34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148 : Rat) / 34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373)
def q11EdgeS003G017082P04LogH1 : Rat := ((10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597 : Rat) / 30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751)
def q11EdgeS003G017082P04LogH2 : Rat := ((3066963317538975052758581263034049913296544015204129805192782664272521366368 : Rat) / 14915326342894787781853973222885980407133168483425071495458664689362187807465)
def q11EdgeS003G017082P04LogH3 : Rat := ((129802276111213263836304781471779887515360026334471 : Rat) / 881601009600037465549153440107880537118110473518397)
def q11EdgeS003G017082P04LogH4 : Rat := ((38384034161044533286100084 : Rat) / 334985394042706921678827531)
def q11EdgeS003G017082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P04LogP1 : Rat := ((129270535885109603655225 : Rat) / 3383690848916231532109369)
def q11EdgeS003G017082P04LogP2 : Rat := ((16710871448023409779716793073459488680669800625 : Rat) / 11449363761039447604534460261141305676858577578161)
def q11EdgeS003G017082P04LogP3 : Rat := ((2160223307193163678841638098452989245174442889425218851074771989515625 : Rat) / 38741107384142305926893436942560988070475762294610575312879648543797890409)
def q11EdgeS003G017082P04LogP4 : Rat := ((279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625 : Rat) / 131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921)
def q11EdgeS003G017082P04LogP5 : Rat := ((36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625 : Rat) / 443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849)
def q11EdgeS003G017082P04LogP6 : Rat := ((4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625 : Rat) / 1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281)
theorem q11EdgeS003G017082P04LogH6_exact : hsum (q11EdgeS003G017082P04LogY ^ 2) 6 0 = q11EdgeS003G017082P04LogH6 := by
  have hBridge1 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt2 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge6 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge8 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082P04LogH5_exact : hsum (q11EdgeS003G017082P04LogY ^ 2) 5 1 = q11EdgeS003G017082P04LogH5 := by
  have hBridge1 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt2 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge6 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge8 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129270535885109603655225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3383690848916231532109369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH6)) = q11EdgeS003G017082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 5 0 q11EdgeS003G017082P04LogH6 q11EdgeS003G017082P04LogH5 q11EdgeS003G017082P04LogH6_exact hBridge32
theorem q11EdgeS003G017082P04LogH4_exact : hsum (q11EdgeS003G017082P04LogY ^ 2) 4 2 = q11EdgeS003G017082P04LogH4 := by
  have hBridge1 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt2 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge6 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge8 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogH4 = N3.frac (38384034161044533286100084) (334985394042706921678827531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37220599338078546853203059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129270535885109603655225 : Int) * (1 : Int) * (37220599338078546853203059 : Int) = (129270535885109603655225 : Int) * 3383690848916231532109369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH5) = N3.frac (129270535885109603655225) (37220599338078546853203059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37220599338078546853203059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334985394042706921678827531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37220599338078546853203059 + (129270535885109603655225 : Int) * 9) * (334985394042706921678827531 : Int) = (38384034161044533286100084 : Int) * 9 * 37220599338078546853203059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH5)) = N3.frac (38384034161044533286100084) (334985394042706921678827531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334985394042706921678827531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334985394042706921678827531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38384034161044533286100084 : Int) * 334985394042706921678827531 = (38384034161044533286100084 : Int) * 334985394042706921678827531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH5)) = q11EdgeS003G017082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 4 1 q11EdgeS003G017082P04LogH5 q11EdgeS003G017082P04LogH4 q11EdgeS003G017082P04LogH5_exact hBridge32
theorem q11EdgeS003G017082P04LogH3_exact : hsum (q11EdgeS003G017082P04LogY ^ 2) 3 3 = q11EdgeS003G017082P04LogH3 := by
  have hBridge1 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt2 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge6 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge8 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogH3 = N3.frac (129802276111213263836304781471779887515360026334471) (881601009600037465549153440107880537118110473518397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P04LogH4 = N3.frac (38384034161044533286100084) (334985394042706921678827531) := rfl
  have hInt19 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334985394042706921678827531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125943001371433923649879062872554362445444353359771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129270535885109603655225 : Int) * (38384034161044533286100084 : Int) * (125943001371433923649879062872554362445444353359771 : Int) = (551324962825620026632245514175075009987953282100 : Int) * 3383690848916231532109369 * 334985394042706921678827531 := rfl
  have hBridge23 : ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH4) = N3.frac (551324962825620026632245514175075009987953282100) (125943001371433923649879062872554362445444353359771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125943001371433923649879062872554362445444353359771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (881601009600037465549153440107880537118110473518397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125943001371433923649879062872554362445444353359771 + (551324962825620026632245514175075009987953282100 : Int) * 7) * (881601009600037465549153440107880537118110473518397 : Int) = (129802276111213263836304781471779887515360026334471 : Int) * 7 * 125943001371433923649879062872554362445444353359771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH4)) = N3.frac (129802276111213263836304781471779887515360026334471) (881601009600037465549153440107880537118110473518397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (881601009600037465549153440107880537118110473518397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (881601009600037465549153440107880537118110473518397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (129802276111213263836304781471779887515360026334471 : Int) * 881601009600037465549153440107880537118110473518397 = (129802276111213263836304781471779887515360026334471 : Int) * 881601009600037465549153440107880537118110473518397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH4)) = q11EdgeS003G017082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 3 2 q11EdgeS003G017082P04LogH4 q11EdgeS003G017082P04LogH3 q11EdgeS003G017082P04LogH4_exact hBridge32
theorem q11EdgeS003G017082P04LogH2_exact : hsum (q11EdgeS003G017082P04LogY ^ 2) 2 4 = q11EdgeS003G017082P04LogH2 := by
  have hBridge1 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt2 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge6 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge8 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogH2 = N3.frac (3066963317538975052758581263034049913296544015204129805192782664272521366368) (14915326342894787781853973222885980407133168483425071495458664689362187807465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P04LogH3 = N3.frac (129802276111213263836304781471779887515360026334471) (881601009600037465549153440107880537118110473518397) := rfl
  have hInt19 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (881601009600037465549153440107880537118110473518397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2983065268578957556370794644577196081426633696685014299091732937872437561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129270535885109603655225 : Int) * (129802276111213263836304781471779887515360026334471 : Int) * (2983065268578957556370794644577196081426633696685014299091732937872437561493 : Int) = (16779609792003499277557323691370766373982063703823101220209945280016760975 : Int) * 3383690848916231532109369 * 881601009600037465549153440107880537118110473518397 := rfl
  have hBridge23 : ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH3) = N3.frac (16779609792003499277557323691370766373982063703823101220209945280016760975) (2983065268578957556370794644577196081426633696685014299091732937872437561493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2983065268578957556370794644577196081426633696685014299091732937872437561493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14915326342894787781853973222885980407133168483425071495458664689362187807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2983065268578957556370794644577196081426633696685014299091732937872437561493 + (16779609792003499277557323691370766373982063703823101220209945280016760975 : Int) * 5) * (14915326342894787781853973222885980407133168483425071495458664689362187807465 : Int) = (3066963317538975052758581263034049913296544015204129805192782664272521366368 : Int) * 5 * 2983065268578957556370794644577196081426633696685014299091732937872437561493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH3)) = N3.frac (3066963317538975052758581263034049913296544015204129805192782664272521366368) (14915326342894787781853973222885980407133168483425071495458664689362187807465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14915326342894787781853973222885980407133168483425071495458664689362187807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14915326342894787781853973222885980407133168483425071495458664689362187807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3066963317538975052758581263034049913296544015204129805192782664272521366368 : Int) * 14915326342894787781853973222885980407133168483425071495458664689362187807465 = (3066963317538975052758581263034049913296544015204129805192782664272521366368 : Int) * 14915326342894787781853973222885980407133168483425071495458664689362187807465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH3)) = q11EdgeS003G017082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 2 3 q11EdgeS003G017082P04LogH3 q11EdgeS003G017082P04LogH2 q11EdgeS003G017082P04LogH3_exact hBridge32
theorem q11EdgeS003G017082P04LogH1_exact : hsum (q11EdgeS003G017082P04LogY ^ 2) 1 5 = q11EdgeS003G017082P04LogH1 := by
  have hBridge1 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt2 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge6 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge8 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogH1 = N3.frac (10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597) (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P04LogH2 = N3.frac (3066963317538975052758581263034049913296544015204129805192782664272521366368) (14915326342894787781853973222885980407133168483425071495458664689362187807465) := rfl
  have hInt19 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14915326342894787781853973222885980407133168483425071495458664689362187807465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10093770651010459110284646543539072756465840520354175518331914927810587575354389343287246220938927917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129270535885109603655225 : Int) * (3066963317538975052758581263034049913296544015204129805192782664272521366368 : Int) * (10093770651010459110284646543539072756465840520354175518331914927810587575354389343287246220938927917 : Int) = (79293598319647374966758242284382840203919152161611968627159628269202275375259411694592168836494560 : Int) * 3383690848916231532109369 * 14915326342894787781853973222885980407133168483425071495458664689362187807465 := rfl
  have hBridge23 : ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH2) = N3.frac (79293598319647374966758242284382840203919152161611968627159628269202275375259411694592168836494560) (10093770651010459110284646543539072756465840520354175518331914927810587575354389343287246220938927917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10093770651010459110284646543539072756465840520354175518331914927810587575354389343287246220938927917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10093770651010459110284646543539072756465840520354175518331914927810587575354389343287246220938927917 + (79293598319647374966758242284382840203919152161611968627159628269202275375259411694592168836494560 : Int) * 3) * (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 : Int) = (10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597 : Int) * 3 * 10093770651010459110284646543539072756465840520354175518331914927810587575354389343287246220938927917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH2)) = N3.frac (10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597) (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597 : Int) * 30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 = (10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597 : Int) * 30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH2)) = q11EdgeS003G017082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 1 4 q11EdgeS003G017082P04LogH2 q11EdgeS003G017082P04LogH1 q11EdgeS003G017082P04LogH2_exact hBridge32
theorem q11EdgeS003G017082P04LogH0_exact : hsum (q11EdgeS003G017082P04LogY ^ 2) 0 6 = q11EdgeS003G017082P04LogH0 := by
  have hBridge1 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt2 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge6 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge8 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082P04LogH0 = N3.frac (34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148) (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082P04LogH1 = N3.frac (10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597) (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751) := rfl
  have hInt19 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129270535885109603655225 : Int) * (10331651445969401235184921270392221277077597976839011424213393812618194401480167578371022727448411597 : Int) * (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) = (445192706332877335915974864221339441957786331738648515808642367765055528737571150963122233616568488859462851064550493214775 : Int) * 3383690848916231532109369 * 30281311953031377330853939630617218269397521561062526554995744783431762726063168029861738662816783751 := rfl
  have hBridge23 : ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH1) = N3.frac (445192706332877335915974864221339441957786331738648515808642367765055528737571150963122233616568488859462851064550493214775) (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 + (445192706332877335915974864221339441957786331738648515808642367765055528737571150963122233616568488859462851064550493214775 : Int) * 1) * (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) = (34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148 : Int) * 1 * 34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH1)) = N3.frac (34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148) (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148 : Int) * 34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 = (34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148 : Int) * 34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082P04LogY ^ 2) * q11EdgeS003G017082P04LogH1)) = q11EdgeS003G017082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 0 5 q11EdgeS003G017082P04LogH1 q11EdgeS003G017082P04LogH0 q11EdgeS003G017082P04LogH1_exact hBridge32
theorem q11EdgeS003G017082P04LogP0_exact : (q11EdgeS003G017082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P04LogP0 := by
  have hBridge1 : q11EdgeS003G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082P04LogP1_exact : (q11EdgeS003G017082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P04LogP1 := by
  have hBridge1 : q11EdgeS003G017082P04LogP1 = N3.frac (129270535885109603655225) (3383690848916231532109369) := rfl
  have hBridge2 : q11EdgeS003G017082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt4 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge8 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge10 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129270535885109603655225 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1 * 3383690848916231532109369 := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogP0 * (q11EdgeS003G017082P04LogY ^ 2)) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129270535885109603655225 : Int) * 3383690848916231532109369 = (129270535885109603655225 : Int) * 3383690848916231532109369 := rfl
  have hBridge19 : (q11EdgeS003G017082P04LogP0 * (q11EdgeS003G017082P04LogY ^ 2)) = q11EdgeS003G017082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 0 q11EdgeS003G017082P04LogP0 q11EdgeS003G017082P04LogP1 q11EdgeS003G017082P04LogP0_exact hBridge19
theorem q11EdgeS003G017082P04LogP2_exact : (q11EdgeS003G017082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P04LogP2 := by
  have hBridge1 : q11EdgeS003G017082P04LogP2 = N3.frac (16710871448023409779716793073459488680669800625) (11449363761039447604534460261141305676858577578161) := rfl
  have hBridge2 : q11EdgeS003G017082P04LogP1 = N3.frac (129270535885109603655225) (3383690848916231532109369) := rfl
  have hBridge3 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt4 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge8 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge10 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge9.trans hBridge8
  have hInt11 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11449363761039447604534460261141305676858577578161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129270535885109603655225 : Int) * (129270535885109603655225 : Int) * (11449363761039447604534460261141305676858577578161 : Int) = (16710871448023409779716793073459488680669800625 : Int) * 3383690848916231532109369 * 3383690848916231532109369 := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogP1 * (q11EdgeS003G017082P04LogY ^ 2)) = N3.frac (16710871448023409779716793073459488680669800625) (11449363761039447604534460261141305676858577578161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11449363761039447604534460261141305676858577578161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11449363761039447604534460261141305676858577578161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16710871448023409779716793073459488680669800625 : Int) * 11449363761039447604534460261141305676858577578161 = (16710871448023409779716793073459488680669800625 : Int) * 11449363761039447604534460261141305676858577578161 := rfl
  have hBridge19 : (q11EdgeS003G017082P04LogP1 * (q11EdgeS003G017082P04LogY ^ 2)) = q11EdgeS003G017082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 1 q11EdgeS003G017082P04LogP1 q11EdgeS003G017082P04LogP2 q11EdgeS003G017082P04LogP1_exact hBridge19
theorem q11EdgeS003G017082P04LogP3_exact : (q11EdgeS003G017082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P04LogP3 := by
  have hBridge1 : q11EdgeS003G017082P04LogP3 = N3.frac (2160223307193163678841638098452989245174442889425218851074771989515625) (38741107384142305926893436942560988070475762294610575312879648543797890409) := rfl
  have hBridge2 : q11EdgeS003G017082P04LogP2 = N3.frac (16710871448023409779716793073459488680669800625) (11449363761039447604534460261141305676858577578161) := rfl
  have hBridge3 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt4 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge8 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge10 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge9.trans hBridge8
  have hInt11 : (11449363761039447604534460261141305676858577578161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38741107384142305926893436942560988070475762294610575312879648543797890409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16710871448023409779716793073459488680669800625 : Int) * (129270535885109603655225 : Int) * (38741107384142305926893436942560988070475762294610575312879648543797890409 : Int) = (2160223307193163678841638098452989245174442889425218851074771989515625 : Int) * 11449363761039447604534460261141305676858577578161 * 3383690848916231532109369 := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogP2 * (q11EdgeS003G017082P04LogY ^ 2)) = N3.frac (2160223307193163678841638098452989245174442889425218851074771989515625) (38741107384142305926893436942560988070475762294610575312879648543797890409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38741107384142305926893436942560988070475762294610575312879648543797890409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38741107384142305926893436942560988070475762294610575312879648543797890409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2160223307193163678841638098452989245174442889425218851074771989515625 : Int) * 38741107384142305926893436942560988070475762294610575312879648543797890409 = (2160223307193163678841638098452989245174442889425218851074771989515625 : Int) * 38741107384142305926893436942560988070475762294610575312879648543797890409 := rfl
  have hBridge19 : (q11EdgeS003G017082P04LogP2 * (q11EdgeS003G017082P04LogY ^ 2)) = q11EdgeS003G017082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 2 q11EdgeS003G017082P04LogP2 q11EdgeS003G017082P04LogP3 q11EdgeS003G017082P04LogP2_exact hBridge19
theorem q11EdgeS003G017082P04LogP4_exact : (q11EdgeS003G017082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P04LogP4 := by
  have hBridge1 : q11EdgeS003G017082P04LogP4 = N3.frac (279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625) (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921) := rfl
  have hBridge2 : q11EdgeS003G017082P04LogP3 = N3.frac (2160223307193163678841638098452989245174442889425218851074771989515625) (38741107384142305926893436942560988070475762294610575312879648543797890409) := rfl
  have hBridge3 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt4 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge8 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge10 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge9.trans hBridge8
  have hInt11 : (38741107384142305926893436942560988070475762294610575312879648543797890409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2160223307193163678841638098452989245174442889425218851074771989515625 : Int) * (129270535885109603655225 : Int) * (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 : Int) = (279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625 : Int) * 38741107384142305926893436942560988070475762294610575312879648543797890409 * 3383690848916231532109369 := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogP3 * (q11EdgeS003G017082P04LogY ^ 2)) = N3.frac (279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625) (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625 : Int) * 131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 = (279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625 : Int) * 131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 := rfl
  have hBridge19 : (q11EdgeS003G017082P04LogP3 * (q11EdgeS003G017082P04LogY ^ 2)) = q11EdgeS003G017082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 3 q11EdgeS003G017082P04LogP3 q11EdgeS003G017082P04LogP4 q11EdgeS003G017082P04LogP3_exact hBridge19
theorem q11EdgeS003G017082P04LogP5_exact : (q11EdgeS003G017082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P04LogP5 := by
  have hBridge1 : q11EdgeS003G017082P04LogP5 = N3.frac (36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625) (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849) := rfl
  have hBridge2 : q11EdgeS003G017082P04LogP4 = N3.frac (279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625) (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921) := rfl
  have hBridge3 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt4 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge8 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge10 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge9.trans hBridge8
  have hInt11 : (131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (279253224552364012342947201812583060733358948661424573145273797774245815260537482877250390625 : Int) * (129270535885109603655225 : Int) * (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 : Int) = (36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625 : Int) * 131087930532603365068631773292715230603452474290313967770544349711825812666940121341392808064141921 * 3383690848916231532109369 := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogP4 * (q11EdgeS003G017082P04LogY ^ 2)) = N3.frac (36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625) (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625 : Int) * 443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 = (36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625 : Int) * 443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 := rfl
  have hBridge19 : (q11EdgeS003G017082P04LogP4 * (q11EdgeS003G017082P04LogY ^ 2)) = q11EdgeS003G017082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 4 q11EdgeS003G017082P04LogP4 q11EdgeS003G017082P04LogP5 q11EdgeS003G017082P04LogP4_exact hBridge19
theorem q11EdgeS003G017082P04LogP6_exact : (q11EdgeS003G017082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P04LogP6 := by
  have hBridge1 : q11EdgeS003G017082P04LogP6 = N3.frac (4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625) (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281) := rfl
  have hBridge2 : q11EdgeS003G017082P04LogP5 = N3.frac (36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625) (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849) := rfl
  have hBridge3 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hInt4 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge8 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge10 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge9.trans hBridge8
  have hInt11 : (443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36099213985528942293305845988741389626642657238377852307862179047498234173617866115391384665240797570935059072265625 : Int) * (129270535885109603655225 : Int) * (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 : Int) = (4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625 : Int) * 443561030946536667429665936172179423085164003047876184855831853210078262042794348587488558654118416738216504568420109757849 * 3383690848916231532109369 := rfl
  have hBridge15 : (q11EdgeS003G017082P04LogP5 * (q11EdgeS003G017082P04LogY ^ 2)) = N3.frac (4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625) (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625 : Int) * 1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 = (4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625 : Int) * 1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 := rfl
  have hBridge19 : (q11EdgeS003G017082P04LogP5 * (q11EdgeS003G017082P04LogY ^ 2)) = q11EdgeS003G017082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04LogY ^ 2) 5 q11EdgeS003G017082P04LogP5 q11EdgeS003G017082P04LogP6 q11EdgeS003G017082P04LogP5_exact hBridge19
def q11EdgeS003G017082P04LogPositive : QI := ⟨((1088826523705 : Rat) / 1099511627776), ((1088826526487 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P04LogPositive_exact : logPos q11EdgeS003G017082P04LogArgument q11EdgeS003G017082P04LogK = q11EdgeS003G017082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082P04LogArgument q11EdgeS003G017082P04LogK q11EdgeS003G017082P04LogDown q11EdgeS003G017082P04LogUp q11EdgeS003G017082P04LogY q11EdgeS003G017082P04LogH0 q11EdgeS003G017082P04LogP6 q11EdgeS003G017082P04LogPositive
    q11EdgeS003G017082P04LogDown_exact q11EdgeS003G017082P04LogUp_exact q11EdgeS003G017082P04LogY_exact q11EdgeS003G017082P04LogH0_exact q11EdgeS003G017082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P04LogDown = N3.frac (739969508011) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G017082P04LogUp = N3.frac (184992377003) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G017082P04LogY = N3.frac (-359542119765) (1839481135787) := rfl
  have hBridge7 : q11EdgeS003G017082P04LogH0 = N3.frac (34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148) (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373) := rfl
  have hBridge8 : q11EdgeS003G017082P04LogP6 = N3.frac (4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625) (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (739969508011 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739969508010 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1839481135787 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1839481135786 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-359542119765 : Int) * 1 < (0 : Int) * 1839481135787 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359542119764 rfl
  have hBridge16 : q11EdgeS003G017082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082P04LogY) = N3.frac (359542119765) (1839481135787) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-359542119765) (1839481135787))
  have hInt18 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-359542119765 : Int) * (34599392089216200728000251949479155019515414566425114749707695064941081706032735992199741249983686577702133702832898944569148 : Int) * (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 : Int) = (-12439938774337164807124946775369809083397612096305244155243272097781145851419072487118105474303645443816403534279989072110422706540010220 : Int) * 1839481135787 * 34154199382883323392084277085257815577557628234686466233899052697176026177295164841236619016367118088842670851768348451354373 := rfl
  have hBridge22 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0) = N3.frac (-12439938774337164807124946775369809083397612096305244155243272097781145851419072487118105474303645443816403534279989072110422706540010220) (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12439938774337164807124946775369809083397612096305244155243272097781145851419072487118105474303645443816403534279989072110422706540010220 : Int) * (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 : Int) = (-24879877548674329614249893550739618166795224192610488310486544195562291702838144974236210948607290887632807068559978144220845413080020440 : Int) * 1 * 62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) = N3.frac (-24879877548674329614249893550739618166795224192610488310486544195562291702838144974236210948607290887632807068559978144220845413080020440) (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2760828308987143806446115294535399147755180500075927335655489688741165188658620501372741202395025275836314122296274612126094615394984842435350605446751729325147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359542119765 : Int) * (4666564736940569611236450971498251528484903335105805089230960900956542497043940897303989067576460801950365791224477068509874734922119140625 : Int) * (2760828308987143806446115294535399147755180500075927335655489688741165188658620501372741202395025275836314122296274612126094615394984842435350605446751729325147 : Int) = (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125 : Int) * 1839481135787 * 1500873401349645501846336839210004757834554664057553824841044009179938425100515619486706728231266737464153009599626143255439714337137677278774187281 := rfl
  have hBridge32 : ((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) = N3.frac (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125) (2760828308987143806446115294535399147755180500075927335655489688741165188658620501372741202395025275836314122296274612126094615394984842435350605446751729325147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1839481135787 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-359542119765 : Int) * (-359542119765 : Int) * (3383690848916231532109369 : Int) = (129270535885109603655225 : Int) * 1839481135787 * 1839481135787 := rfl
  have hBridge37 : (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) = N3.frac (129270535885109603655225) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082P04LogY ^ 2) = (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogY) := pow_two q11EdgeS003G017082P04LogY
  have hBridge39 : (q11EdgeS003G017082P04LogY ^ 2) = N3.frac (129270535885109603655225) (3383690848916231532109369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3383690848916231532109369 - (129270535885109603655225 : Int) * 1) * (3383690848916231532109369 : Int) = (3254420313031121928454144 : Int) * 1 * 3383690848916231532109369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2)) = N3.frac (3254420313031121928454144) (3383690848916231532109369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2760828308987143806446115294535399147755180500075927335655489688741165188658620501372741202395025275836314122296274612126094615394984842435350605446751729325147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3383690848916231532109369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2655353615545850496443794566874156609144895352829989405074934529923710207016353901952287260067249457114411957353441290466866264729157188378762009820529764073472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3254420313031121928454144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125 : Int) * 3383690848916231532109369 * (2655353615545850496443794566874156609144895352829989405074934529923710207016353901952287260067249457114411957353441290466866264729157188378762009820529764073472 : Int) = (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125 : Int) * 2760828308987143806446115294535399147755180500075927335655489688741165188658620501372741202395025275836314122296274612126094615394984842435350605446751729325147 * (3254420313031121928454144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))) = N3.frac (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125) (2655353615545850496443794566874156609144895352829989405074934529923710207016353901952287260067249457114411957353441290466866264729157188378762009820529764073472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2655353615545850496443794566874156609144895352829989405074934529923710207016353901952287260067249457114411957353441290466866264729157188378762009820529764073472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125 : Int) * (1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 : Int) = (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125 : Int) * 1 * 2655353615545850496443794566874156609144895352829989405074934529923710207016353901952287260067249457114411957353441290466866264729157188378762009820529764073472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2)))) = N3.frac (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125) (1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G017082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G017082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G017082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((184992377003 : Int) * 1099511627776 - (739969508011 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G017082P04LogUp - q11EdgeS003G017082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (739969508011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (739969508011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (739969508011 : Int) = (1 : Int) * 1099511627776 * (739969508011 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082P04LogUp - q11EdgeS003G017082P04LogDown) / q11EdgeS003G017082P04LogDown) = N3.frac (1) (739969508011) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24879877548674329614249893550739618166795224192610488310486544195562291702838144974236210948607290887632807068559978144220845413080020440 : Int) * 1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 - (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125 : Int) * 62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551) * (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) = (-40484789569258993614241330871879565582109014407712325523341462474196332537450975648218003314554052150869096892852235120980769406352164834078364473301842836742305 : Int) * 62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 * 1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) = N3.frac (-40484789569258993614241330871879565582109014407712325523341462474196332537450975648218003314554052150869096892852235120980769406352164834078364473301842836742305) (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-40484789569258993614241330871879565582109014407712325523341462474196332537450975648218003314554052150869096892852235120980769406352164834078364473301842836742305 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672) * (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 : Int) = (48273862636159074505623664706503872119942717862632592641987704949024337947678505315930895203922713835242164326223358205993706295983174801623545096772663906484668062390922680299 : Int) * 102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) + ((q11EdgeS003G017082P04LogK : Rat) * L2.lo)) = N3.frac (48273862636159074505623664706503872119942717862632592641987704949024337947678505315930895203922713835242164326223358205993706295983174801623545096772663906484668062390922680299) (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24879877548674329614249893550739618166795224192610488310486544195562291702838144974236210948607290887632807068559978144220845413080020440 : Int) * 1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 + (1677826577540211998850495544927974952542613423905059302339024655997749505532484756566052402946826547949666362893989920165673492028516188006192626953125 : Int) * 62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551) * (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) = (-40484789310873700673048683048903251663200871716149858241962329913986535513797551796215350803381982097057808508603615235306321700838447061686871520348178285961055 : Int) * 62826005472721870200172411538014864432324287372586960697770053856904722400078153653701325481842789124624268950761440326714524564469246551 * 1327676807772925248221897283437078304572447676414994702537467264961855103508176950976143630033624728557205978676720645233433132364578594189381004910264882036736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) = N3.frac (-40484789310873700673048683048903251663200871716149858241962329913986535513797551796215350803381982097057808508603615235306321700838447061686871520348178285961055) (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (739969508011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-40484789310873700673048683048903251663200871716149858241962329913986535513797551796215350803381982097057808508603615235306321700838447061686871520348178285961055 : Int) * 739969508011 + (1 : Int) * 102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672) * (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) = (-40484789310735544825960730433165038552868851541558520555162065331272700136418446799609248122915186524682069003398528155149430247141886709362988482890613718359903 : Int) * 102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 * 739969508011 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) + ((q11EdgeS003G017082P04LogUp - q11EdgeS003G017082P04LogDown) / q11EdgeS003G017082P04LogDown)) = N3.frac (-40484789310735544825960730433165038552868851541558520555162065331272700136418446799609248122915186524682069003398528155149430247141886709362988482890613718359903) (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-40484789310735544825960730433165038552868851541558520555162065331272700136418446799609248122915186524682069003398528155149430247141886709362988482890613718359903 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672) * (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 : Int) = (48273862759432661154796000649302275629781935548238173461634327647375025730549417299140925224435831089803280548833300248358374608020877888515351075926952304220057139938082252821 : Int) * 102231114198515244113086090824655029452078471083954592095384979402062842970129625225163059512589104098904860358107489682974351192072551752582337378090395916828672 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) + ((q11EdgeS003G017082P04LogUp - q11EdgeS003G017082P04LogDown) / q11EdgeS003G017082P04LogDown)) + ((q11EdgeS003G017082P04LogK : Rat) * L2.hi)) = N3.frac (48273862759432661154796000649302275629781935548238173461634327647375025730549417299140925224435831089803280548833300248358374608020877888515351075926952304220057139938082252821) (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1088826523705 : Int) * 48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 ≤ (48273862636159074505623664706503872119942717862632592641987704949024337947678505315930895203922713835242164326223358205993706295983174801623545096772663906484668062390922680299 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34010184110372070419371161892254564004097822890206465870776184253369138423351325329148639800008513652163247804804266548316147113613126700199547618000684386483322662110336385024 rfl
  have hInt115 : (48273862636159074505623664706503872119942717862632592641987704949024337947678505315930895203922713835242164326223358205993706295983174801623545096772663906484668062390922680299 : Int) * 1099511627776 < ((1088826523705 : Int)+1) * 48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14737409863987081474762449226374428768995625311905060663964730759974120896969579033130803708420586431619358490832620850868247337562826093199470373108398749516677337889663614975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) + ((q11EdgeS003G017082P04LogK : Rat) * L2.lo))) = N3.frac (1088826523705) 1099511627776 := root129_rdn_cert (1088826523705 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1088826526487 : Int)-1) * 48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 < (48273862759432661154796000649302275629781935548238173461634327647375025730549417299140925224435831089803280548833300248358374608020877888515351075926952304220057139938082252821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7693259834827188448382908702415531573817944137633576920765686779317853751800783374220466181126239050112889760014817375416394945877968793831674388629039945051837650994877956095 rfl
  have hInt119 : (48273862759432661154796000649302275629781935548238173461634327647375025730549417299140925224435831089803280548833300248358374608020877888515351075926952304220057139938082252821 : Int) * 1099511627776 ≤ (1088826526487 : Int) * 48747593974359151894133611118628992773093448202111526534740915013343259320320904362279443508429100083782606295636887399184394451175952793399017991109083136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41054334139531963445750702416213461199275504064477949613975228234025405568520120988058977327302861033669716535622070023767999505297983999567343602480043190948162349005122043904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) + ((q11EdgeS003G017082P04LogUp - q11EdgeS003G017082P04LogDown) / q11EdgeS003G017082P04LogDown)) + ((q11EdgeS003G017082P04LogK : Rat) * L2.hi))) = N3.frac (1088826526487) 1099511627776 := root129_rup_cert (1088826526487 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082P04LogPositive.lo = N3.frac (1088826523705) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G017082P04LogPositive.hi = N3.frac (1088826526487) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1088826523705 : Int) * 1099511627776 = (1088826523705 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) + ((q11EdgeS003G017082P04LogK : Rat) * L2.lo))) = q11EdgeS003G017082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1088826526487 : Int) * 1099511627776 = (1088826526487 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082P04LogY * q11EdgeS003G017082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082P04LogY) * q11EdgeS003G017082P04LogP6) / ((1 : Rat) - (q11EdgeS003G017082P04LogY ^ 2))))) + ((q11EdgeS003G017082P04LogUp - q11EdgeS003G017082P04LogDown) / q11EdgeS003G017082P04LogDown)) + ((q11EdgeS003G017082P04LogK : Rat) * L2.hi))) = q11EdgeS003G017082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082P04LogValue : QI := ⟨((1088826523705 : Rat) / 1099511627776), ((1088826526487 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G017082P04LogValue_exact : logI q11EdgeS003G017082P04LogArgument = q11EdgeS003G017082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082P04LogArgument q11EdgeS003G017082P04LogK q11EdgeS003G017082P04LogPositive q11EdgeS003G017082P04LogValue q11EdgeS003G017082P04LogK_exact q11EdgeS003G017082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P04LogArgument = N3.frac (69523632138745086128501410442170861049273881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (69523632138745086128501410442170861049273881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69523632138745086128501410442170861049273880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P04LogPositive.lo = N3.frac (1088826523705) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G017082P04LogPositive.hi = N3.frac (1088826526487) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G017082P04LogValue.lo = N3.frac (1088826523705) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G017082P04LogValue.hi = N3.frac (1088826526487) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1088826523705 : Int) * 1099511627776 = (1088826523705 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G017082P04LogPositive.lo = q11EdgeS003G017082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1088826526487 : Int) * 1099511627776 = (1088826526487 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G017082P04LogPositive.hi = q11EdgeS003G017082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082P04AtanMagnitude : Rat := ((8208240784567376452859 : Rat) / 1465747372950000000000)
def q11EdgeS003G017082P04AtanReduced : Rat := ((1465747372950000000000 : Rat) / 8208240784567376452859)
def q11EdgeS003G017082P04AtanRatio : Rat := ((-2345251292767376452859 : Rat) / 34298710511219505811436)
def q11EdgeS003G017082P04AtanDown : Rat := ((-37590787351 : Rat) / 549755813888)
def q11EdgeS003G017082P04AtanUp : Rat := ((-75181574701 : Rat) / 1099511627776)
def q11EdgeS003G017082P04AtanIndex : Nat := 1
theorem q11EdgeS003G017082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082P04AtanArgument = q11EdgeS003G017082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082P04AtanArgument = N3.frac (8208240784567376452859) (1465747372950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (0 : Int) * 1465747372950000000000 ≤ (8208240784567376452859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8208240784567376452859 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082P04AtanMagnitude = N3.frac (8208240784567376452859) (1465747372950000000000) := rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8208240784567376452859 : Int) * 1465747372950000000000 = (8208240784567376452859 : Int) * 1465747372950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082P04AtanArgument = q11EdgeS003G017082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082P04AtanMagnitude = q11EdgeS003G017082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G017082P04AtanMagnitude = N3.frac (8208240784567376452859) (1465747372950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (1 : Int) * 1465747372950000000000 < (8208240784567376452859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6742493411617376452858 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1465747372950000000000 * (8208240784567376452859 : Int) = (1465747372950000000000 : Int) * 1 * (8208240784567376452859 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082P04AtanMagnitude) = N3.frac (1465747372950000000000) (8208240784567376452859) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082P04AtanReduced = N3.frac (1465747372950000000000) (8208240784567376452859) := rfl
  have hInt14 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1465747372950000000000 : Int) * 8208240784567376452859 = (1465747372950000000000 : Int) * 8208240784567376452859 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082P04AtanMagnitude) = q11EdgeS003G017082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082P04AtanIndex_exact : atIdx q11EdgeS003G017082P04AtanReduced = q11EdgeS003G017082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G017082P04AtanReduced = N3.frac (1465747372950000000000) (8208240784567376452859) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8208240784567376452859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8208240784567376452858 rfl
  have hInt12 : (1 : Int) * 8208240784567376452859 ≤ (1465747372950000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3517738199032623547141 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G017082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8208240784567376452859 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8208240784567376452858 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1465747372950000000000 : Int) * 8 < (3 : Int) * 8208240784567376452859 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12898743370102129358576 rfl
  have hBridge25 : q11EdgeS003G017082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G017082P04AtanIndex]
theorem q11EdgeS003G017082P04AtanRatio_exact : (q11EdgeS003G017082P04AtanReduced - (q11EdgeS003G017082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082P04AtanReduced * ((q11EdgeS003G017082P04AtanIndex : Rat) / 4)) = q11EdgeS003G017082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G017082P04AtanReduced = N3.frac (1465747372950000000000) (8208240784567376452859) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G017082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G017082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G017082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32832963138269505811436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1465747372950000000000 : Int) * 4 - (1 : Int) * 8208240784567376452859) * (32832963138269505811436 : Int) = (-2345251292767376452859 : Int) * 8208240784567376452859 * 4 := rfl
  have hBridge16 : (q11EdgeS003G017082P04AtanReduced - ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2345251292767376452859) (32832963138269505811436) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465747372950000000000 : Int) * (1 : Int) * (8208240784567376452859 : Int) = (366436843237500000000 : Int) * 8208240784567376452859 * 4 := rfl
  have hBridge22 : (q11EdgeS003G017082P04AtanReduced * ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (366436843237500000000) (8208240784567376452859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8208240784567376452859 + (366436843237500000000 : Int) * 1) * (8208240784567376452859 : Int) = (8574677627804876452859 : Int) * 1 * 8208240784567376452859 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082P04AtanReduced * ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8574677627804876452859) (8208240784567376452859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32832963138269505811436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8208240784567376452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34298710511219505811436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8574677627804876452859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2345251292767376452859 : Int) * 8208240784567376452859 * (34298710511219505811436 : Int) = (-2345251292767376452859 : Int) * 32832963138269505811436 * (8574677627804876452859 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082P04AtanReduced - ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P04AtanReduced * ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2345251292767376452859) (34298710511219505811436) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082P04AtanRatio = N3.frac (-2345251292767376452859) (34298710511219505811436) := rfl
  have hInt35 : (34298710511219505811436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34298710511219505811436 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2345251292767376452859 : Int) * 34298710511219505811436 = (-2345251292767376452859 : Int) * 34298710511219505811436 := rfl
  have hBridge38 : ((q11EdgeS003G017082P04AtanReduced - ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082P04AtanReduced * ((q11EdgeS003G017082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082P04AtanDown_exact : rdn q11EdgeS003G017082P04AtanRatio = q11EdgeS003G017082P04AtanDown := by
  have hBridge1 : q11EdgeS003G017082P04AtanRatio = N3.frac (-2345251292767376452859) (34298710511219505811436) := rfl
  have hInt2 : 0 < (34298710511219505811436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-75181574702 : Int) * 34298710511219505811436 ≤ (-2345251292767376452859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27095465890026740880488 rfl
  have hInt4 : (-2345251292767376452859 : Int) * 1099511627776 < ((-75181574702 : Int)+1) * 34298710511219505811436 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7203244621192764930947 rfl
  have hBridge5 : (rdn q11EdgeS003G017082P04AtanRatio) = N3.frac (-75181574702) 1099511627776 := root129_rdn_cert (-75181574702 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75181574702 : Int) * 549755813888 = (-37590787351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082P04AtanRatio) = q11EdgeS003G017082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082P04AtanUp_exact : rup q11EdgeS003G017082P04AtanRatio = q11EdgeS003G017082P04AtanUp := by
  have hBridge1 : q11EdgeS003G017082P04AtanRatio = N3.frac (-2345251292767376452859) (34298710511219505811436) := rfl
  have hInt2 : 0 < (34298710511219505811436 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-75181574701 : Int)-1) * 34298710511219505811436 < (-2345251292767376452859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27095465890026740880487 rfl
  have hInt4 : (-2345251292767376452859 : Int) * 1099511627776 ≤ (-75181574701 : Int) * 34298710511219505811436 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7203244621192764930948 rfl
  have hBridge5 : (rup q11EdgeS003G017082P04AtanRatio) = N3.frac (-75181574701) 1099511627776 := root129_rup_cert (-75181574701 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082P04AtanUp = N3.frac (-75181574701) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-75181574701 : Int) * 1099511627776 = (-75181574701 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082P04AtanRatio) = q11EdgeS003G017082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082P04AtanH0 : Rat := ((8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G017082P04AtanH1 : Rat := ((9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G017082P04AtanH2 : Rat := ((19067980195580735129656781652862936429611708985278140282743032388497947317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G017082P04AtanH3 : Rat := ((9010282526241836718711659520405102340719926769439 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G017082P04AtanH4 : Rat := ((3311828398297217316067175 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G017082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082P04AtanP1 : Rat := ((1413067293668101597201 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G017082P04AtanP2 : Rat := ((1996759176434492880257946637968527251034401 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G017082P04AtanP3 : Rat := ((2821555085551236241135507851101434811515313637332270187496311601 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G017082P04AtanP4 : Rat := ((3987047208675354267312232455558859930719053354187258203562162054515127612924485428801 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G017082P04AtanP5 : Rat := ((5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G017082P04AtanP6 : Rat := ((7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G017082P04AtanH6_exact : hsum (-q11EdgeS003G017082P04AtanDown ^ 2) 6 0 = q11EdgeS003G017082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge8 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (-1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082P04AtanH5_exact : hsum (-q11EdgeS003G017082P04AtanDown ^ 2) 5 1 = q11EdgeS003G017082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge8 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (-1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1413067293668101597201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH6)) = q11EdgeS003G017082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P04AtanDown ^ 2) 5 0 q11EdgeS003G017082P04AtanH6 q11EdgeS003G017082P04AtanH5 q11EdgeS003G017082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f209d13089b5a15f : q11EdgeS003G017082P04AtanH4 = N3.frac (3311828398297217316067175) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanH4_exact : hsum (-q11EdgeS003G017082P04AtanDown ^ 2) 4 2 = q11EdgeS003G017082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge8 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (-1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P04AtanH4 = N3.frac (3311828398297217316067175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f209d13089b5a15f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1413067293668101597201 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1413067293668101597201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH5) = N3.frac (-1413067293668101597201) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1413067293668101597201 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3311828398297217316067175 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH5)) = N3.frac (3311828398297217316067175) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3311828398297217316067175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3311828398297217316067175 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH5)) = q11EdgeS003G017082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P04AtanDown ^ 2) 4 1 q11EdgeS003G017082P04AtanH5 q11EdgeS003G017082P04AtanH4 q11EdgeS003G017082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c686710b7497fada : q11EdgeS003G017082P04AtanH3 = N3.frac (9010282526241836718711659520405102340719926769439) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanH3_exact : hsum (-q11EdgeS003G017082P04AtanDown ^ 2) 3 3 = q11EdgeS003G017082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge8 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (-1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P04AtanH3 = N3.frac (9010282526241836718711659520405102340719926769439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c686710b7497fada
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P04AtanH4 = N3.frac (3311828398297217316067175) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f209d13089b5a15f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1413067293668101597201 : Int) * (3311828398297217316067175 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-4679836391875012524805768860985549057307977175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH4) = N3.frac (-4679836391875012524805768860985549057307977175) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-4679836391875012524805768860985549057307977175 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9010282526241836718711659520405102340719926769439 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH4)) = N3.frac (9010282526241836718711659520405102340719926769439) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9010282526241836718711659520405102340719926769439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9010282526241836718711659520405102340719926769439 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH4)) = q11EdgeS003G017082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P04AtanDown ^ 2) 3 2 q11EdgeS003G017082P04AtanH4 q11EdgeS003G017082P04AtanH3 q11EdgeS003G017082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_74149603593b1114 : q11EdgeS003G017082P04AtanH2 = N3.frac (19067980195580735129656781652862936429611708985278140282743032388497947317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanH2_exact : hsum (-q11EdgeS003G017082P04AtanDown ^ 2) 2 4 = q11EdgeS003G017082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge8 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (-1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P04AtanH2 = N3.frac (19067980195580735129656781652862936429611708985278140282743032388497947317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_74149603593b1114
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P04AtanH3 = N3.frac (9010282526241836718711659520405102340719926769439) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c686710b7497fada
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1413067293668101597201 : Int) * (9010282526241836718711659520405102340719926769439 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-12732135544541537822472319473795624916553017115634249633496951974740239 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH3) = N3.frac (-12732135544541537822472319473795624916553017115634249633496951974740239) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-12732135544541537822472319473795624916553017115634249633496951974740239 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19067980195580735129656781652862936429611708985278140282743032388497947317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH3)) = N3.frac (19067980195580735129656781652862936429611708985278140282743032388497947317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19067980195580735129656781652862936429611708985278140282743032388497947317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19067980195580735129656781652862936429611708985278140282743032388497947317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH3)) = q11EdgeS003G017082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P04AtanDown ^ 2) 2 3 q11EdgeS003G017082P04AtanH3 q11EdgeS003G017082P04AtanH2 q11EdgeS003G017082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c9a6efa5bfffa535 : q11EdgeS003G017082P04AtanH1 = N3.frac (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanH1_exact : hsum (-q11EdgeS003G017082P04AtanDown ^ 2) 1 5 = q11EdgeS003G017082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge8 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (-1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P04AtanH1 = N3.frac (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9a6efa5bfffa535
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P04AtanH2 = N3.frac (19067980195580735129656781652862936429611708985278140282743032388497947317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_74149603593b1114
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1413067293668101597201 : Int) * (19067980195580735129656781652862936429611708985278140282743032388497947317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-26944339170686227976678637971172520925841543219889269626725479909957676427499355424797652659717 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH2) = N3.frac (-26944339170686227976678637971172520925841543219889269626725479909957676427499355424797652659717) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-26944339170686227976678637971172520925841543219889269626725479909957676427499355424797652659717 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH2)) = N3.frac (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH2)) = q11EdgeS003G017082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P04AtanDown ^ 2) 1 4 q11EdgeS003G017082P04AtanH2 q11EdgeS003G017082P04AtanH1 q11EdgeS003G017082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f316fdf40145469 : q11EdgeS003G017082P04AtanH0 = N3.frac (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanH0_exact : hsum (-q11EdgeS003G017082P04AtanDown ^ 2) 0 6 = q11EdgeS003G017082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge8 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (-1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082P04AtanH0 = N3.frac (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f316fdf40145469
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082P04AtanH1 = N3.frac (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c9a6efa5bfffa535
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1413067293668101597201 : Int) * (9610028420550607307828985700410986433629329251006415219782778649131697726996875001124113325511163 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-13579616852300987574896786604826549605436690168561050332048146118780994775340455600501176219292055724900694620055054763 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH1) = N3.frac (-13579616852300987574896786604826549605436690168561050332048146118780994775340455600501176219292055724900694620055054763) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-13579616852300987574896786604826549605436690168561050332048146118780994775340455600501176219292055724900694620055054763 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH1)) = N3.frac (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082P04AtanDown ^ 2)) * q11EdgeS003G017082P04AtanH1)) = q11EdgeS003G017082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082P04AtanDown ^ 2) 0 5 q11EdgeS003G017082P04AtanH1 q11EdgeS003G017082P04AtanH0 q11EdgeS003G017082P04AtanH1_exact hBridge33
theorem q11EdgeS003G017082P04AtanP0_exact : (q11EdgeS003G017082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e0e4a8f4512ed7d9 : q11EdgeS003G017082P04AtanP1 = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanP1_exact : (q11EdgeS003G017082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G017082P04AtanP1 = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e0e4a8f4512ed7d9
  have hBridge2 : q11EdgeS003G017082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge10 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1413067293668101597201 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04AtanP0 * (q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1413067293668101597201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1413067293668101597201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P04AtanP0 * (q11EdgeS003G017082P04AtanDown ^ 2)) = q11EdgeS003G017082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04AtanDown ^ 2) 0 q11EdgeS003G017082P04AtanP0 q11EdgeS003G017082P04AtanP1 q11EdgeS003G017082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fcc12760b1cdd6c3 : q11EdgeS003G017082P04AtanP2 = N3.frac (1996759176434492880257946637968527251034401) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanP2_exact : (q11EdgeS003G017082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G017082P04AtanP2 = N3.frac (1996759176434492880257946637968527251034401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fcc12760b1cdd6c3
  have hBridge2 : q11EdgeS003G017082P04AtanP1 = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e0e4a8f4512ed7d9
  have hBridge3 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge10 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1413067293668101597201 : Int) * (1413067293668101597201 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1996759176434492880257946637968527251034401 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04AtanP1 * (q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (1996759176434492880257946637968527251034401) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1996759176434492880257946637968527251034401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1996759176434492880257946637968527251034401 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P04AtanP1 * (q11EdgeS003G017082P04AtanDown ^ 2)) = q11EdgeS003G017082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04AtanDown ^ 2) 1 q11EdgeS003G017082P04AtanP1 q11EdgeS003G017082P04AtanP2 q11EdgeS003G017082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_616952c082c31d0a : q11EdgeS003G017082P04AtanP3 = N3.frac (2821555085551236241135507851101434811515313637332270187496311601) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanP3_exact : (q11EdgeS003G017082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G017082P04AtanP3 = N3.frac (2821555085551236241135507851101434811515313637332270187496311601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_616952c082c31d0a
  have hBridge2 : q11EdgeS003G017082P04AtanP2 = N3.frac (1996759176434492880257946637968527251034401) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fcc12760b1cdd6c3
  have hBridge3 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge10 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1996759176434492880257946637968527251034401 : Int) * (1413067293668101597201 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2821555085551236241135507851101434811515313637332270187496311601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04AtanP2 * (q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (2821555085551236241135507851101434811515313637332270187496311601) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2821555085551236241135507851101434811515313637332270187496311601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2821555085551236241135507851101434811515313637332270187496311601 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P04AtanP2 * (q11EdgeS003G017082P04AtanDown ^ 2)) = q11EdgeS003G017082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04AtanDown ^ 2) 2 q11EdgeS003G017082P04AtanP2 q11EdgeS003G017082P04AtanP3 q11EdgeS003G017082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5ac403b92e116da : q11EdgeS003G017082P04AtanP4 = N3.frac (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanP4_exact : (q11EdgeS003G017082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G017082P04AtanP4 = N3.frac (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d5ac403b92e116da
  have hBridge2 : q11EdgeS003G017082P04AtanP3 = N3.frac (2821555085551236241135507851101434811515313637332270187496311601) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_616952c082c31d0a
  have hBridge3 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge10 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2821555085551236241135507851101434811515313637332270187496311601 : Int) * (1413067293668101597201 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04AtanP3 * (q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P04AtanP3 * (q11EdgeS003G017082P04AtanDown ^ 2)) = q11EdgeS003G017082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04AtanDown ^ 2) 3 q11EdgeS003G017082P04AtanP3 q11EdgeS003G017082P04AtanP4 q11EdgeS003G017082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9da9898b0beb7c4c : q11EdgeS003G017082P04AtanP5 = N3.frac (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanP5_exact : (q11EdgeS003G017082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G017082P04AtanP5 = N3.frac (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9da9898b0beb7c4c
  have hBridge2 : q11EdgeS003G017082P04AtanP4 = N3.frac (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d5ac403b92e116da
  have hBridge3 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge10 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3987047208675354267312232455558859930719053354187258203562162054515127612924485428801 : Int) * (1413067293668101597201 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04AtanP4 * (q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P04AtanP4 * (q11EdgeS003G017082P04AtanDown ^ 2)) = q11EdgeS003G017082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04AtanDown ^ 2) 4 q11EdgeS003G017082P04AtanP4 q11EdgeS003G017082P04AtanP5 q11EdgeS003G017082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_07a4936ec14ae05b : q11EdgeS003G017082P04AtanP6 = N3.frac (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanP6_exact : (q11EdgeS003G017082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G017082P04AtanP6 = N3.frac (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07a4936ec14ae05b
  have hBridge2 : q11EdgeS003G017082P04AtanP5 = N3.frac (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9da9898b0beb7c4c
  have hBridge3 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-37590787351 : Int) * (-37590787351 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1413067293668101597201 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082P04AtanDown ^ 2) = (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanDown) := pow_two q11EdgeS003G017082P04AtanDown
  have hBridge10 : (q11EdgeS003G017082P04AtanDown ^ 2) = N3.frac (1413067293668101597201) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5633966008889841578558687631239114613391204837503998915134870858643880259855106830104960511275999466386001 : Int) * (1413067293668101597201 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082P04AtanP5 * (q11EdgeS003G017082P04AtanDown ^ 2)) = N3.frac (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082P04AtanP5 * (q11EdgeS003G017082P04AtanDown ^ 2)) = q11EdgeS003G017082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082P04AtanDown ^ 2) 5 q11EdgeS003G017082P04AtanP5 q11EdgeS003G017082P04AtanP6 q11EdgeS003G017082P04AtanP5_exact hBridge19
def q11EdgeS003G017082P04AtanSeries : QI := ⟨((-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323 : Rat) / (3465 * 2 ^ 507)), ((-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS003G017082P04AtanShifted : QI := ⟨((24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869 : Rat) / (330448150634765625 * 2 ^ 507)), ((24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS003G017082P04AtanPositive : QI := ⟨((193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437 : Rat) / (330448150634765625 * 2 ^ 507)), ((193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851 : Rat) / (330448150634765625 * 2 ^ 507))⟩
def q11EdgeS003G017082P04AtanValue : QI := ⟨((383204167661 : Rat) / 274877906944), ((766408335323 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_346dadd3ae924b0c : q11EdgeS003G017082P04AtanSeries.lo = N3.frac (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3586f1d9e6747d7 : q11EdgeS003G017082P04AtanSeries.hi = N3.frac (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanSeries_exact : atser q11EdgeS003G017082P04AtanRatio = q11EdgeS003G017082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082P04AtanRatio q11EdgeS003G017082P04AtanDown q11EdgeS003G017082P04AtanUp q11EdgeS003G017082P04AtanH0 q11EdgeS003G017082P04AtanP6 q11EdgeS003G017082P04AtanSeries
    q11EdgeS003G017082P04AtanDown_exact q11EdgeS003G017082P04AtanUp_exact q11EdgeS003G017082P04AtanH0_exact q11EdgeS003G017082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P04AtanDown = N3.frac (-37590787351) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G017082P04AtanUp = N3.frac (-75181574701) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082P04AtanH0 = N3.frac (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1f316fdf40145469
  have hBridge7 : q11EdgeS003G017082P04AtanP6 = N3.frac (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_07a4936ec14ae05b
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-37590787351 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37590787350 rfl
  have hBridge11 : q11EdgeS003G017082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-37590787351 : Int) * (8724209277260138722540103146003021247809046290449856402752165399206750265271880969586726508463986836780377128510384461397 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-327949895747107274627765807931005677329924533758415934164342460676360973305598117727518334531864430823074302127417861683629295389347 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanH0) = N3.frac (-327949895747107274627765807931005677329924533758415934164342460676360973305598117727518334531864430823074302127417861683629295389347) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G017082P04AtanDown) = N3.frac (37590787351) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-37590787351) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (37590787351 : Int) * (7961173100800044063728218096206556244406747145692044198666748035554672002800439079115619249570280809892039740195403979287183201 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (299266765096675744371037338712650715555515215103335849204574923119232662591824581912465508353278624054007723141326718172923712268570490551 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G017082P04AtanDown) * q11EdgeS003G017082P04AtanP6) = N3.frac (299266765096675744371037338712650715555515215103335849204574923119232662591824581912465508353278624054007723141326718172923712268570490551) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (299266765096675744371037338712650715555515215103335849204574923119232662591824581912465508353278624054007723141326718172923712268570490551 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (23020520392051980336233641439434670427347324238718142246505763316864050968601890916343500642559894158000594087794362936378747097582345427 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G017082P04AtanDown) * q11EdgeS003G017082P04AtanP6) / (13 : Rat)) = N3.frac (23020520392051980336233641439434670427347324238718142246505763316864050968601890916343500642559894158000594087794362936378747097582345427) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-327949895747107274627765807931005677329924533758415934164342460676360973305598117727518334531864430823074302127417861683629295389347 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (23020520392051980336233641439434670427347324238718142246505763316864050968601890916343500642559894158000594087794362936378747097582345427 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanH0) - (((-q11EdgeS003G017082P04AtanDown) * q11EdgeS003G017082P04AtanP6) / (13 : Rat))) = N3.frac (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-327949895747107274627765807931005677329924533758415934164342460676360973305598117727518334531864430823074302127417861683629295389347 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (23020520392051980336233641439434670427347324238718142246505763316864050968601890916343500642559894158000594087794362936378747097582345427 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-99116774127150883390959517081426089130768053811410478794692732487861191151576424470524450987278873879089634530062311415248202362418926670103295954734472213 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanH0) + (((-q11EdgeS003G017082P04AtanDown) * q11EdgeS003G017082P04AtanP6) / (13 : Rat))) = N3.frac (-99116774127150883390959517081426089130768053811410478794692732487861191151576424470524450987278873879089634530062311415248202362418926670103295954734472213) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-75181574701 : Int) * 549755813888 - (-37590787351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G017082P04AtanUp - q11EdgeS003G017082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-99116774127150883390959517081426089130768053811410478794692732487861191151576424470524450987278873879089634530062311415248202362418926670103295954734472213 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanH0) + (((-q11EdgeS003G017082P04AtanDown) * q11EdgeS003G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P04AtanUp - q11EdgeS003G017082P04AtanDown)) = N3.frac (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G017082P04AtanSeries.lo = N3.frac (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_346dadd3ae924b0c
  have hBridge53 : q11EdgeS003G017082P04AtanSeries.hi = N3.frac (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3586f1d9e6747d7
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanH0) - (((-q11EdgeS003G017082P04AtanDown) * q11EdgeS003G017082P04AtanP6) / (13 : Rat))) = q11EdgeS003G017082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G017082P04AtanDown * q11EdgeS003G017082P04AtanH0) + (((-q11EdgeS003G017082P04AtanDown) * q11EdgeS003G017082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G017082P04AtanUp - q11EdgeS003G017082P04AtanDown)) = q11EdgeS003G017082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2538f7fe8aee1ad2 : q11EdgeS003G017082P04AtanShifted.lo = N3.frac (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2aab408070a44067 : q11EdgeS003G017082P04AtanShifted.hi = N3.frac (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanShifted_exact : atanS q11EdgeS003G017082P04AtanReduced = q11EdgeS003G017082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082P04AtanReduced q11EdgeS003G017082P04AtanRatio q11EdgeS003G017082P04AtanIndex q11EdgeS003G017082P04AtanSeries q11EdgeS003G017082P04AtanShifted
    q11EdgeS003G017082P04AtanIndex_exact q11EdgeS003G017082P04AtanRatio_exact q11EdgeS003G017082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G017082P04AtanSeries.lo = N3.frac (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_346dadd3ae924b0c
  have hBridge9 : q11EdgeS003G017082P04AtanSeries.hi = N3.frac (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a3586f1d9e6747d7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-99116774127151042923165834001649819229903229093676540311649706804586959436516210338397663398382924139549087470128826359365230777354075774820682200388281323 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G017082P04AtanSeries.lo) = N3.frac (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (-99116774125830466065905206402503086884523751901081024135960539490091784551832538597110084791756796163377354295678912939133007788647841802460628241283996693 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G017082P04AtanSeries.hi) = N3.frac (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G017082P04AtanShifted.lo = N3.frac (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2538f7fe8aee1ad2
  have hBridge21 : q11EdgeS003G017082P04AtanShifted.hi = N3.frac (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2aab408070a44067
  have hInt22 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G017082P04AtanSeries.lo) = q11EdgeS003G017082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G017082P04AtanSeries.hi) = q11EdgeS003G017082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G017082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4cd400015b07ab76 : q11EdgeS003G017082P04AtanPositive.lo = N3.frac (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a946c99d91bd4113 : q11EdgeS003G017082P04AtanPositive.hi = N3.frac (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G017082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082P04AtanPositive_exact : atanP q11EdgeS003G017082P04AtanMagnitude = q11EdgeS003G017082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082P04AtanMagnitude q11EdgeS003G017082P04AtanReduced q11EdgeS003G017082P04AtanShifted q11EdgeS003G017082P04AtanPositive
    q11EdgeS003G017082P04AtanReduced_exact q11EdgeS003G017082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P04AtanMagnitude = N3.frac (8208240784567376452859) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (1 : Int) * 1465747372950000000000 < (8208240784567376452859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6742493411617376452858 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082P04AtanShifted.lo = N3.frac (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2538f7fe8aee1ad2
  have hBridge24 : q11EdgeS003G017082P04AtanShifted.hi = N3.frac (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2aab408070a44067
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (24466202572838738583846957378425353745101738104384128923126660665476342817379848462564780074165561012861528563625942669416909378997446617215053668981028211967956148310523 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P04AtanShifted.hi) = N3.frac (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) - (24466202572712798560409051494257212758682444034972901722840613924465942514917563371503800886258444075859786288660019031665201776210929964368901360102058370101079113444869 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) = (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P04AtanShifted.lo) = N3.frac (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082P04AtanPositive.lo = N3.frac (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cd400015b07ab76
  have hBridge46 : q11EdgeS003G017082P04AtanPositive.hi = N3.frac (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a946c99d91bd4113
  have hInt47 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082P04AtanShifted.hi) = q11EdgeS003G017082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) = (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082P04AtanShifted.lo) = q11EdgeS003G017082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082P04AtanValue_exact : atanI q11EdgeS003G017082P04AtanArgument = q11EdgeS003G017082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082P04AtanArgument q11EdgeS003G017082P04AtanMagnitude q11EdgeS003G017082P04AtanPositive q11EdgeS003G017082P04AtanValue
    q11EdgeS003G017082P04AtanMagnitude_exact q11EdgeS003G017082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P04AtanArgument = N3.frac (8208240784567376452859) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (0 : Int) * 1465747372950000000000 ≤ (8208240784567376452859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8208240784567376452859 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082P04AtanPositive.lo = N3.frac (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4cd400015b07ab76
  have hBridge10 : q11EdgeS003G017082P04AtanPositive.hi = N3.frac (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851) (((330448150634765625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a946c99d91bd4113
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1532816670644 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) ≤ (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15885792857406069921363513012400609912278655015735788806942529332226917032593193215731584240240832376391701582608426086229880359560064464712082371957457843233146758234112 rfl
  have hInt13 : (193019646458678848273621573156668907606774696822110073280597256915208538813711475649219755943148585541813546800686830527794527815448655540679174959123454061013986081746437 : Int) * 1099511627776 < ((1532816670644 : Int)+1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 122569998846208817524873087323385902080283169807741011675962800141077570327541051567844232042831163528488942466488200452429028257767729565192499513994542156766853241765887 rfl
  have hBridge14 : (rdn q11EdgeS003G017082P04AtanPositive.lo) = N3.frac (1532816670644) 1099511627776 := root129_rdn_cert (1532816670644 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1532816670646 : Int)-1) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) < (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15902522087319437392810121531547590433023259039372399432292035158250359347985590379500589114483143123869212465089805818056127677192384898152950557006949402919519310053375 rfl
  have hInt17 : (193019646458804788297751757999355123030425173893200233040846112780336323118588287387647257567856373702733168157068114145070638638480655326218621811089062873030386026041851 : Int) * 1099511627776 ≤ (1532816670646 : Int) * ((330448150634765625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 122553269616295450053426478804238921559538565784104401050613294315054128012148654404075227168588852781011431584006820720602780940135409131751631328945050597080480689946624 rfl
  have hBridge18 : (rup q11EdgeS003G017082P04AtanPositive.hi) = N3.frac (1532816670646) 1099511627776 := root129_rup_cert (1532816670646 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082P04AtanValue.lo = N3.frac (383204167661) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G017082P04AtanValue.hi = N3.frac (766408335323) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1532816670644 : Int) * 274877906944 = (383204167661 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082P04AtanPositive.lo) = q11EdgeS003G017082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1532816670646 : Int) * 549755813888 = (766408335323 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082P04AtanPositive.hi) = q11EdgeS003G017082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082P04 : EV := ⟨⟨((-113621010881 : Rat) / 274877906944), ((-113621010319 : Rat) / 274877906944)⟩, ⟨((1088826523705 : Rat) / 2199023255552), ((1088826526487 : Rat) / 2199023255552)⟩, ⟨((383204167661 : Rat) / 274877906944), ((766408335323 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G017082P04AtU_exact : edge q11EdgeS003G017082P04U q11EdgeS003G017082Y = q11EdgeS003G017082P04 := by
  refine q11Edge082_exact q11EdgeS003G017082P04U q11EdgeS003G017082Y q11EdgeS003G017082P04LogArgument q11EdgeS003G017082P04AtanArgument q11EdgeS003G017082P04LogValue q11EdgeS003G017082P04AtanValue q11EdgeS003G017082P04
    q11EdgeS003G017082P04LogArgument_exact q11EdgeS003G017082P04AtanArgument_exact q11EdgeS003G017082P04LogValue_exact q11EdgeS003G017082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082P04U = N3.frac (8208240784567376452859) (5081936475708313205000) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (5081936475708313205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081936475708313204999 rfl
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (8208240784567376452859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8208240784567376452859 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082P04LogValue.lo = N3.frac (1088826523705) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G017082P04LogValue.hi = N3.frac (1088826526487) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1088826523705 : Int) * (2199023255552 : Int) = (1088826523705 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.lo) = N3.frac (1088826523705) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1088826526487 : Int) * (2199023255552 : Int) = (1088826526487 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.hi) = N3.frac (1088826526487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082P04AtanValue.lo = N3.frac (383204167661) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G017082P04AtanValue.hi = N3.frac (766408335323) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1088826523705 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1110196731847 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1110196731847) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8208240784567376452859 : Int) * (-1110196731847 : Int) * (11175296493320552269209571164160000 : Int) = (-9112762093239956531739005259500573 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9112762093239956531739005259500573) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (383204167661 : Int) * (2182675096351670365079994368 : Int) = (877625784457190775265546875 : Int) * 1016387295141662641 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.lo) = N3.frac (877625784457190775265546875) (2182675096351670365079994368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2182675096351670365079994368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9112762093239956531739005259500573 : Int) * 2182675096351670365079994368 + (877625784457190775265546875 : Int) * 11175296493320552269209571164160000) * (11175296493320552269209571164160000 : Int) = (-4619318076819139762379405259500573 : Int) * 11175296493320552269209571164160000 * 2182675096351670365079994368 := rfl
  have hBridge57 : ((q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.lo)) = N3.frac (-4619318076819139762379405259500573) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1088826526487 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1110196729065 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1110196729065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2235059298664110453841914232832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8208240784567376452859 : Int) * (-1110196729065 : Int) * (2235059298664110453841914232832000 : Int) = (-1822552414080926133814512793529367 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1822552414080926133814512793529367) (2235059298664110453841914232832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (766408335323 : Int) * (4365350192703340730159988736 : Int) = (1755251568916671780801328125 : Int) * 1016387295141662641 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.hi) = N3.frac (1755251568916671780801328125) (4365350192703340730159988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2235059298664110453841914232832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4365350192703340730159988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2235059298664110453841914232832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1822552414080926133814512793529367 : Int) * 4365350192703340730159988736 + (1755251568916671780801328125 : Int) * 2235059298664110453841914232832000) * (2235059298664110453841914232832000 : Int) = (-923863610795590182044232793529367 : Int) * 2235059298664110453841914232832000 * 4365350192703340730159988736 := rfl
  have hBridge77 : ((q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.hi)) = N3.frac (-923863610795590182044232793529367) (2235059298664110453841914232832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11175296493320552269209571164160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-454484043524 : Int) * 11175296493320552269209571164160000 ≤ (-4619318076819139762379405259500573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5388280317333982277218080865124352 rfl
  have hInt80 : (-4619318076819139762379405259500573 : Int) * 1099511627776 < ((-454484043524 : Int)+1) * 11175296493320552269209571164160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5787016175986569991991490299035647 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.lo))) = N3.frac (-454484043524) 1099511627776 := root129_rdn_cert (-454484043524 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2235059298664110453841914232832000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-454484041276 : Int)-1) * 2235059298664110453841914232832000 < (-923863610795590182044232793529367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1729959000317185380558446377566207 rfl
  have hInt84 : (-923863610795590182044232793529367 : Int) * 1099511627776 ≤ (-454484041276 : Int) * 2235059298664110453841914232832000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505100298346925073283467855265792 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.hi))) = N3.frac (-454484041276) 1099511627776 := root129_rup_cert (-454484041276 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082P04.g.lo = N3.frac (-113621010881) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-454484043524 : Int) * 274877906944 = (-113621010881 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.lo))) = q11EdgeS003G017082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082P04.g.hi = N3.frac (-113621010319) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-454484041276 : Int) * 274877906944 = (-113621010319 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082P04AtanValue.hi))) = q11EdgeS003G017082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082P04.l.lo = N3.frac (1088826523705) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1088826523705 : Int) * 2199023255552 = (1088826523705 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.lo) = q11EdgeS003G017082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082P04.l.hi = N3.frac (1088826526487) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1088826526487 : Int) * 2199023255552 = (1088826526487 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082P04LogValue.hi) = q11EdgeS003G017082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082P04.a.lo = N3.frac (383204167661) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (383204167661 : Int) * 274877906944 = (383204167661 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G017082P04AtanValue.lo = q11EdgeS003G017082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082P04.a.hi = N3.frac (766408335323) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (766408335323 : Int) * 549755813888 = (766408335323 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G017082P04AtanValue.hi = q11EdgeS003G017082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082P04_exact : edge (q11EdgeS003G017082X - pinnedEdge 4) q11EdgeS003G017082Y = q11EdgeS003G017082P04 := by
  rw [q11EdgeS003G017082P04U_exact]
  exact q11EdgeS003G017082P04AtU_exact

end Li2Lean.P0.Q11Data
end
