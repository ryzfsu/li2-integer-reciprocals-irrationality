/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G025.Coordinates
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
def q11EdgeS002G025082P00U : Rat := ((10768840769322772475751 : Rat) / 5032881635875131245000)
def q11EdgeS002G025082P00LogArgument : Rat := ((116830104448492160962583547456140429883014001 : Rat) / 25329897560729137168116225845975250025000000)
def q11EdgeS002G025082P00AtanArgument : Rat := ((3589613589774257491917 : Rat) / 309510892550000000000)
theorem q11EdgeS002G025082P00U_exact : q11EdgeS002G025082X - pinnedEdge 0 = q11EdgeS002G025082P00U := by
  have hBridge1 : q11EdgeS002G025082X = N3.frac (12027061178291555287001) (5032881635875131245000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027061178291555287001 : Int) * 32 - (8 : Int) * 5032881635875131245000) * (5032881635875131245000 : Int) = (10768840769322772475751 : Int) * 5032881635875131245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G025082X - pinnedEdge 0) = N3.frac (10768840769322772475751) (5032881635875131245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G025082P00U = N3.frac (10768840769322772475751) (5032881635875131245000) := rfl
  have hInt9 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10768840769322772475751 : Int) * 5032881635875131245000 = (10768840769322772475751 : Int) * 5032881635875131245000 := rfl
  have hBridge12 : (q11EdgeS002G025082X - pinnedEdge 0) = q11EdgeS002G025082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G025082P00LogArgument_exact : q11EdgeS002G025082P00U ^ 2 + q11EdgeS002G025082Y ^ 2 = q11EdgeS002G025082P00LogArgument := by
  have hBridge1 : q11EdgeS002G025082P00U = N3.frac (10768840769322772475751) (5032881635875131245000) := rfl
  have hInt2 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10768840769322772475751 : Int) * (10768840769322772475751 : Int) * (25329897560729137168116225845975250025000000 : Int) = (115967931515028282153061047456140429883014001 : Int) * 5032881635875131245000 * 5032881635875131245000 := rfl
  have hBridge6 : (q11EdgeS002G025082P00U * q11EdgeS002G025082P00U) = N3.frac (115967931515028282153061047456140429883014001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00U ^ 2) = (q11EdgeS002G025082P00U * q11EdgeS002G025082P00U) := pow_two q11EdgeS002G025082P00U
  have hBridge8 : (q11EdgeS002G025082P00U ^ 2) = N3.frac (115967931515028282153061047456140429883014001) (25329897560729137168116225845975250025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt10 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (810945570000000 : Int) * (810945570000000 : Int) * (19320682336896044826083580287161 : Int) = (657632717502624900000000000000 : Int) * 4395529812991381 * 4395529812991381 := rfl
  have hBridge14 : (q11EdgeS002G025082Y * q11EdgeS002G025082Y) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G025082Y ^ 2) = (q11EdgeS002G025082Y * q11EdgeS002G025082Y) := pow_two q11EdgeS002G025082Y
  have hBridge16 : (q11EdgeS002G025082Y ^ 2) = N3.frac (657632717502624900000000000000) (19320682336896044826083580287161) := hBridge15.trans hBridge14
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19320682336896044826083580287161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((115967931515028282153061047456140429883014001 : Int) * 19320682336896044826083580287161 + (657632717502624900000000000000 : Int) * 25329897560729137168116225845975250025000000) * (25329897560729137168116225845975250025000000 : Int) = (116830104448492160962583547456140429883014001 : Int) * 25329897560729137168116225845975250025000000 * 19320682336896044826083580287161 := rfl
  have hBridge21 : ((q11EdgeS002G025082P00U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = N3.frac (116830104448492160962583547456140429883014001) (25329897560729137168116225845975250025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G025082P00LogArgument = N3.frac (116830104448492160962583547456140429883014001) (25329897560729137168116225845975250025000000) := rfl
  have hInt23 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (116830104448492160962583547456140429883014001 : Int) * 25329897560729137168116225845975250025000000 = (116830104448492160962583547456140429883014001 : Int) * 25329897560729137168116225845975250025000000 := rfl
  have hBridge26 : ((q11EdgeS002G025082P00U ^ 2) + (q11EdgeS002G025082Y ^ 2)) = q11EdgeS002G025082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G025082P00AtanArgument_exact : q11EdgeS002G025082P00U / q11EdgeS002G025082Y = q11EdgeS002G025082P00AtanArgument := by
  have hBridge1 : q11EdgeS002G025082P00U = N3.frac (10768840769322772475751) (5032881635875131245000) := rfl
  have hBridge2 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
  have hInt3 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (810945570000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10768840769322772475751 : Int) * 4395529812991381 * (309510892550000000000 : Int) = (3589613589774257491917 : Int) * 5032881635875131245000 * (810945570000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G025082P00U / q11EdgeS002G025082Y) = N3.frac (3589613589774257491917) (309510892550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G025082P00AtanArgument = N3.frac (3589613589774257491917) (309510892550000000000) := rfl
  have hInt10 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3589613589774257491917 : Int) * 309510892550000000000 = (3589613589774257491917 : Int) * 309510892550000000000 := rfl
  have hBridge13 : (q11EdgeS002G025082P00U / q11EdgeS002G025082Y) = q11EdgeS002G025082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G025082P00LogK : Int := 2
def q11EdgeS002G025082P00LogDown : Rat := ((633915208339 : Rat) / 549755813888)
def q11EdgeS002G025082P00LogUp : Rat := ((1267830416679 : Rat) / 1099511627776)
def q11EdgeS002G025082P00LogY : Rat := ((84159394451 : Rat) / 1183671022227)
theorem q11EdgeS002G025082P00LogK_exact : logRed q11EdgeS002G025082P00LogArgument = q11EdgeS002G025082P00LogK := by
  have hBridge1 : q11EdgeS002G025082P00LogArgument = N3.frac (116830104448492160962583547456140429883014001) (25329897560729137168116225845975250025000000) := rfl
  have hInt2 : (25329897560729137168116225845975250025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (641769622768587461388621151301460087986001 : Int) * 116830104448492160962583547456140429883014001 + (-2960059821803921909221874983189425409840391 : Int) * 25329897560729137168116225845975250025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G025082P00LogArgument.num = (116830104448492160962583547456140429883014001 : Int) ∧ q11EdgeS002G025082P00LogArgument.den = (25329897560729137168116225845975250025000000 : Nat) := N3.canonical hInt2 (641769622768587461388621151301460087986001) (-2960059821803921909221874983189425409840391) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 116830104448492160962583547456140429883014001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (116830104448492160962583547456140429883014001 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 116830104448492160962583547456140429883014001 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25329897560729137168116225845975250025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25329897560729137168116225845975250025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25329897560729137168116225845975250025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (116830104448492160962583547456140429883014001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (116830104448492160962583547456140429883014001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G025082P00LogArgument / pow2z (2 : Int)) = N3.frac (116830104448492160962583547456140429883014001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (101319590242916548672464903383901000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101319590242916548672464903383901000099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (116830104448492160962583547456140429883014001 : Int) * 3 ≤ (4 : Int) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54788047626189711802108971167182710750957997 rfl
  have hBridge42 : (q11EdgeS002G025082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (101319590242916548672464903383901000100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101319590242916548672464903383901000099999999 rfl
  have hInt45 : (2 : Int) * 101319590242916548672464903383901000100000000 ≤ (116830104448492160962583547456140429883014001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147851132859643385542820835600619289449042003 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G025082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G025082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G025082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 116830104448492160962583547456140429883014001 : Int) - (Nat.log2 25329897560729137168116225845975250025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G025082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G025082P00LogDown_exact : rdn (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK) = q11EdgeS002G025082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogArgument = N3.frac (116830104448492160962583547456140429883014001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116830104448492160962583547456140429883014001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (116830104448492160962583547456140429883014001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK) = N3.frac (116830104448492160962583547456140429883014001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101319590242916548672464903383901000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1267830416678 : Int) * 101319590242916548672464903383901000100000000 ≤ (116830104448492160962583547456140429883014001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80603507353193091355290873233197824708491776 rfl
  have hInt18 : (116830104448492160962583547456140429883014001 : Int) * 1099511627776 < ((1267830416678 : Int)+1) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20716082889723457317174030150703175391508223 rfl
  have hBridge19 : (rdn (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK)) = N3.frac (1267830416678) 1099511627776 := root129_rdn_cert (1267830416678 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P00LogDown = N3.frac (633915208339) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267830416678 : Int) * 549755813888 = (633915208339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK)) = q11EdgeS002G025082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P00LogUp_exact : rup (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK) = q11EdgeS002G025082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G025082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G025082P00LogK]
  have hBridge8 : pow2z q11EdgeS002G025082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogArgument = N3.frac (116830104448492160962583547456140429883014001) (25329897560729137168116225845975250025000000) := rfl
  have hInt10 : (25329897560729137168116225845975250025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101319590242916548672464903383901000100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116830104448492160962583547456140429883014001 : Int) * 1 * (101319590242916548672464903383901000100000000 : Int) = (116830104448492160962583547456140429883014001 : Int) * 25329897560729137168116225845975250025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK) = N3.frac (116830104448492160962583547456140429883014001) (101319590242916548672464903383901000100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101319590242916548672464903383901000100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1267830416679 : Int)-1) * 101319590242916548672464903383901000100000000 < (116830104448492160962583547456140429883014001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80603507353193091355290873233197824708491775 rfl
  have hInt18 : (116830104448492160962583547456140429883014001 : Int) * 1099511627776 ≤ (1267830416679 : Int) * 101319590242916548672464903383901000100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20716082889723457317174030150703175391508224 rfl
  have hBridge19 : (rup (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK)) = N3.frac (1267830416679) 1099511627776 := root129_rup_cert (1267830416679 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G025082P00LogUp = N3.frac (1267830416679) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1267830416679 : Int) * 1099511627776 = (1267830416679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G025082P00LogArgument / pow2z q11EdgeS002G025082P00LogK)) = q11EdgeS002G025082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G025082P00LogY_exact : logCoordinate q11EdgeS002G025082P00LogDown = q11EdgeS002G025082P00LogY := by
  have hBridge1 : q11EdgeS002G025082P00LogDown = N3.frac (633915208339) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((633915208339 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (84159394451 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G025082P00LogDown - (1 : Rat)) = N3.frac (84159394451) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((633915208339 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1183671022227 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G025082P00LogDown + (1 : Rat)) = N3.frac (1183671022227) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84159394451 : Int) * 549755813888 * (1183671022227 : Int) = (84159394451 : Int) * 549755813888 * (1183671022227 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G025082P00LogDown - (1 : Rat)) / (q11EdgeS002G025082P00LogDown + (1 : Rat))) = N3.frac (84159394451) (1183671022227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G025082P00LogDown = ((q11EdgeS002G025082P00LogDown - (1 : Rat)) / (q11EdgeS002G025082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G025082P00LogDown = N3.frac (84159394451) (1183671022227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt23 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84159394451 : Int) * 1183671022227 = (84159394451 : Int) * 1183671022227 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G025082P00LogDown = q11EdgeS002G025082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G025082P00LogH0 : Rat := ((63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836 : Rat) / 62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905)
def q11EdgeS002G025082P00LogH1 : Rat := ((15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531 : Rat) / 44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945)
def q11EdgeS002G025082P00LogH2 : Rat := ((6440719960483162563658582865893382434502204359666358125104094873152574816 : Rat) / 32087278489601547479097545501067351907841272571143365164460266666038383705)
def q11EdgeS002G025082P00LogH3 : Rat := ((656922417518751080819410156391355457789875068615 : Rat) / 4580373020832381040716662733281744888570968597629)
def q11EdgeS002G025082P00LogH4 : Rat := ((52106374446223075739924 : Rat) / 467025696286637042679843)
def q11EdgeS002G025082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P00LogP1 : Rat := ((7082803674359009591401 : Rat) / 1401077088859911128039529)
def q11EdgeS002G025082P00LogP2 : Rat := ((50166107889513487182081371101265912973142801 : Rat) / 1963017008928163303164284028549319237958986541841)
def q11EdgeS002G025082P00LogP3 : Rat := ((355316693288136626981390561688921318384939419059788096073834654201 : Rat) / 2750338156251561212494075328662915877814966220383717014096594285660432889)
def q11EdgeS002G025082P00LogP4 : Rat := ((2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601 : Rat) / 3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281)
def q11EdgeS002G025082P00LogP5 : Rat := ((17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001 : Rat) / 5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649)
def q11EdgeS002G025082P00LogP6 : Rat := ((126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401 : Rat) / 7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321)
theorem q11EdgeS002G025082P00LogH6_exact : hsum (q11EdgeS002G025082P00LogY ^ 2) 6 0 = q11EdgeS002G025082P00LogH6 := by
  have hBridge1 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt2 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge6 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge8 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G025082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G025082P00LogH5_exact : hsum (q11EdgeS002G025082P00LogY ^ 2) 5 1 = q11EdgeS002G025082P00LogH5 := by
  have hBridge1 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt2 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge6 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge8 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7082803674359009591401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1401077088859911128039529 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH6)) = q11EdgeS002G025082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 5 0 q11EdgeS002G025082P00LogH6 q11EdgeS002G025082P00LogH5 q11EdgeS002G025082P00LogH6_exact hBridge32
theorem q11EdgeS002G025082P00LogH4_exact : hsum (q11EdgeS002G025082P00LogY ^ 2) 4 2 = q11EdgeS002G025082P00LogH4 := by
  have hBridge1 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt2 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge6 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge8 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogH4 = N3.frac (52106374446223075739924) (467025696286637042679843) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7082803674359009591401 : Int) * (1 : Int) * (1401077088859911128039529 : Int) = (643891243123546326491 : Int) * 1401077088859911128039529 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH5) = N3.frac (643891243123546326491) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (467025696286637042679843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1401077088859911128039529 + (643891243123546326491 : Int) * 9) * (467025696286637042679843 : Int) = (52106374446223075739924 : Int) * 9 * 1401077088859911128039529 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH5)) = N3.frac (52106374446223075739924) (467025696286637042679843) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (467025696286637042679843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (467025696286637042679843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52106374446223075739924 : Int) * 467025696286637042679843 = (52106374446223075739924 : Int) * 467025696286637042679843 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH5)) = q11EdgeS002G025082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 4 1 q11EdgeS002G025082P00LogH5 q11EdgeS002G025082P00LogH4 q11EdgeS002G025082P00LogH5_exact hBridge32
theorem q11EdgeS002G025082P00LogH3_exact : hsum (q11EdgeS002G025082P00LogY ^ 2) 3 3 = q11EdgeS002G025082P00LogH3 := by
  have hBridge1 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt2 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge6 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge8 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogH3 = N3.frac (656922417518751080819410156391355457789875068615) (4580373020832381040716662733281744888570968597629) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P00LogH4 = N3.frac (52106374446223075739924) (467025696286637042679843) := rfl
  have hInt19 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (467025696286637042679843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (654339002976054434388094676183106412652995513947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7082803674359009591401 : Int) * (52106374446223075739924 : Int) * (654339002976054434388094676183106412652995513947 : Int) = (369059220385235204473640029749863590982793524 : Int) * 1401077088859911128039529 * 467025696286637042679843 := rfl
  have hBridge23 : ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH4) = N3.frac (369059220385235204473640029749863590982793524) (654339002976054434388094676183106412652995513947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (654339002976054434388094676183106412652995513947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4580373020832381040716662733281744888570968597629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 654339002976054434388094676183106412652995513947 + (369059220385235204473640029749863590982793524 : Int) * 7) * (4580373020832381040716662733281744888570968597629 : Int) = (656922417518751080819410156391355457789875068615 : Int) * 7 * 654339002976054434388094676183106412652995513947 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH4)) = N3.frac (656922417518751080819410156391355457789875068615) (4580373020832381040716662733281744888570968597629) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4580373020832381040716662733281744888570968597629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4580373020832381040716662733281744888570968597629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (656922417518751080819410156391355457789875068615 : Int) * 4580373020832381040716662733281744888570968597629 = (656922417518751080819410156391355457789875068615 : Int) * 4580373020832381040716662733281744888570968597629 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH4)) = q11EdgeS002G025082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 3 2 q11EdgeS002G025082P00LogH4 q11EdgeS002G025082P00LogH3 q11EdgeS002G025082P00LogH4_exact hBridge32
theorem q11EdgeS002G025082P00LogH2_exact : hsum (q11EdgeS002G025082P00LogY ^ 2) 2 4 = q11EdgeS002G025082P00LogH2 := by
  have hBridge1 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt2 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge6 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge8 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogH2 = N3.frac (6440719960483162563658582865893382434502204359666358125104094873152574816) (32087278489601547479097545501067351907841272571143365164460266666038383705) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P00LogH3 = N3.frac (656922417518751080819410156391355457789875068615) (4580373020832381040716662733281744888570968597629) := rfl
  have hInt19 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4580373020832381040716662733281744888570968597629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6417455697920309495819509100213470381568254514228673032892053333207676741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7082803674359009591401 : Int) * (656922417518751080819410156391355457789875068615 : Int) * (6417455697920309495819509100213470381568254514228673032892053333207676741 : Int) = (4652852512570613567814753135982410586789969087537018442408307988979615 : Int) * 1401077088859911128039529 * 4580373020832381040716662733281744888570968597629 := rfl
  have hBridge23 : ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH3) = N3.frac (4652852512570613567814753135982410586789969087537018442408307988979615) (6417455697920309495819509100213470381568254514228673032892053333207676741) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6417455697920309495819509100213470381568254514228673032892053333207676741 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32087278489601547479097545501067351907841272571143365164460266666038383705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6417455697920309495819509100213470381568254514228673032892053333207676741 + (4652852512570613567814753135982410586789969087537018442408307988979615 : Int) * 5) * (32087278489601547479097545501067351907841272571143365164460266666038383705 : Int) = (6440719960483162563658582865893382434502204359666358125104094873152574816 : Int) * 5 * 6417455697920309495819509100213470381568254514228673032892053333207676741 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH3)) = N3.frac (6440719960483162563658582865893382434502204359666358125104094873152574816) (32087278489601547479097545501067351907841272571143365164460266666038383705) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32087278489601547479097545501067351907841272571143365164460266666038383705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32087278489601547479097545501067351907841272571143365164460266666038383705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6440719960483162563658582865893382434502204359666358125104094873152574816 : Int) * 32087278489601547479097545501067351907841272571143365164460266666038383705 = (6440719960483162563658582865893382434502204359666358125104094873152574816 : Int) * 32087278489601547479097545501067351907841272571143365164460266666038383705 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH3)) = q11EdgeS002G025082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 2 3 q11EdgeS002G025082P00LogH3 q11EdgeS002G025082P00LogH2 q11EdgeS002G025082P00LogH3_exact hBridge32
theorem q11EdgeS002G025082P00LogH1_exact : hsum (q11EdgeS002G025082P00LogY ^ 2) 1 5 = q11EdgeS002G025082P00LogH1 := by
  have hBridge1 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt2 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge6 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge8 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogH1 = N3.frac (15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531) (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P00LogH2 = N3.frac (6440719960483162563658582865893382434502204359666358125104094873152574816) (32087278489601547479097545501067351907841272571143365164460266666038383705) := rfl
  have hInt19 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32087278489601547479097545501067351907841272571143365164460266666038383705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7082803674359009591401 : Int) * (6440719960483162563658582865893382434502204359666358125104094873152574816 : Int) * (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) = (45618355001627558862361594662702425885730360206384165774684654875188978410327118793423242757216 : Int) * 1401077088859911128039529 * 32087278489601547479097545501067351907841272571143365164460266666038383705 := rfl
  have hBridge23 : ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH2) = N3.frac (45618355001627558862361594662702425885730360206384165774684654875188978410327118793423242757216) (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 + (45618355001627558862361594662702425885730360206384165774684654875188978410327118793423242757216 : Int) * 3) * (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) = (15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531 : Int) * 3 * 44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH2)) = N3.frac (15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531) (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531 : Int) * 44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 = (15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531 : Int) * 44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH2)) = q11EdgeS002G025082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 1 4 q11EdgeS002G025082P00LogH2 q11EdgeS002G025082P00LogH1 q11EdgeS002G025082P00LogH2_exact hBridge32
theorem q11EdgeS002G025082P00LogH0_exact : hsum (q11EdgeS002G025082P00LogY ^ 2) 0 6 = q11EdgeS002G025082P00LogH0 := by
  have hBridge1 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt2 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge6 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge8 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G025082P00LogH0 = N3.frac (63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836) (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G025082P00LogH1 = N3.frac (15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531) (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945) := rfl
  have hInt19 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7082803674359009591401 : Int) * (15031201933551021646868865232427613308240694759989134495879698176177917858139616033495156745915531 : Int) * (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) = (106463052284987425651326402698877660896780859671464711699440925042809460443582322449118447895372532013724477559969948931 : Int) * 1401077088859911128039529 * 44956750735648182264019510913294732647064893199348250990315040563908186639187866744105200509474945 := rfl
  have hBridge23 : ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH1) = N3.frac (106463052284987425651326402698877660896780859671464711699440925042809460443582322449118447895372532013724477559969948931) (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 + (106463052284987425651326402698877660896780859671464711699440925042809460443582322449118447895372532013724477559969948931 : Int) * 1) * (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) = (63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836 : Int) * 1 * 62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH1)) = N3.frac (63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836) (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836 : Int) * 62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 = (63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836 : Int) * 62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G025082P00LogY ^ 2) * q11EdgeS002G025082P00LogH1)) = q11EdgeS002G025082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 0 5 q11EdgeS002G025082P00LogH1 q11EdgeS002G025082P00LogH0 q11EdgeS002G025082P00LogH1_exact hBridge32
theorem q11EdgeS002G025082P00LogP0_exact : (q11EdgeS002G025082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P00LogP0 := by
  have hBridge1 : q11EdgeS002G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G025082P00LogP1_exact : (q11EdgeS002G025082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P00LogP1 := by
  have hBridge1 : q11EdgeS002G025082P00LogP1 = N3.frac (7082803674359009591401) (1401077088859911128039529) := rfl
  have hBridge2 : q11EdgeS002G025082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt4 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge8 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge10 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7082803674359009591401 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1 * 1401077088859911128039529 := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogP0 * (q11EdgeS002G025082P00LogY ^ 2)) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7082803674359009591401 : Int) * 1401077088859911128039529 = (7082803674359009591401 : Int) * 1401077088859911128039529 := rfl
  have hBridge19 : (q11EdgeS002G025082P00LogP0 * (q11EdgeS002G025082P00LogY ^ 2)) = q11EdgeS002G025082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 0 q11EdgeS002G025082P00LogP0 q11EdgeS002G025082P00LogP1 q11EdgeS002G025082P00LogP0_exact hBridge19
theorem q11EdgeS002G025082P00LogP2_exact : (q11EdgeS002G025082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P00LogP2 := by
  have hBridge1 : q11EdgeS002G025082P00LogP2 = N3.frac (50166107889513487182081371101265912973142801) (1963017008928163303164284028549319237958986541841) := rfl
  have hBridge2 : q11EdgeS002G025082P00LogP1 = N3.frac (7082803674359009591401) (1401077088859911128039529) := rfl
  have hBridge3 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt4 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge8 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge10 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge9.trans hBridge8
  have hInt11 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1963017008928163303164284028549319237958986541841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7082803674359009591401 : Int) * (7082803674359009591401 : Int) * (1963017008928163303164284028549319237958986541841 : Int) = (50166107889513487182081371101265912973142801 : Int) * 1401077088859911128039529 * 1401077088859911128039529 := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogP1 * (q11EdgeS002G025082P00LogY ^ 2)) = N3.frac (50166107889513487182081371101265912973142801) (1963017008928163303164284028549319237958986541841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1963017008928163303164284028549319237958986541841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1963017008928163303164284028549319237958986541841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50166107889513487182081371101265912973142801 : Int) * 1963017008928163303164284028549319237958986541841 = (50166107889513487182081371101265912973142801 : Int) * 1963017008928163303164284028549319237958986541841 := rfl
  have hBridge19 : (q11EdgeS002G025082P00LogP1 * (q11EdgeS002G025082P00LogY ^ 2)) = q11EdgeS002G025082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 1 q11EdgeS002G025082P00LogP1 q11EdgeS002G025082P00LogP2 q11EdgeS002G025082P00LogP1_exact hBridge19
theorem q11EdgeS002G025082P00LogP3_exact : (q11EdgeS002G025082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P00LogP3 := by
  have hBridge1 : q11EdgeS002G025082P00LogP3 = N3.frac (355316693288136626981390561688921318384939419059788096073834654201) (2750338156251561212494075328662915877814966220383717014096594285660432889) := rfl
  have hBridge2 : q11EdgeS002G025082P00LogP2 = N3.frac (50166107889513487182081371101265912973142801) (1963017008928163303164284028549319237958986541841) := rfl
  have hBridge3 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt4 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge8 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge10 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge9.trans hBridge8
  have hInt11 : (1963017008928163303164284028549319237958986541841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2750338156251561212494075328662915877814966220383717014096594285660432889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50166107889513487182081371101265912973142801 : Int) * (7082803674359009591401 : Int) * (2750338156251561212494075328662915877814966220383717014096594285660432889 : Int) = (355316693288136626981390561688921318384939419059788096073834654201 : Int) * 1963017008928163303164284028549319237958986541841 * 1401077088859911128039529 := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogP2 * (q11EdgeS002G025082P00LogY ^ 2)) = N3.frac (355316693288136626981390561688921318384939419059788096073834654201) (2750338156251561212494075328662915877814966220383717014096594285660432889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2750338156251561212494075328662915877814966220383717014096594285660432889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2750338156251561212494075328662915877814966220383717014096594285660432889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (355316693288136626981390561688921318384939419059788096073834654201 : Int) * 2750338156251561212494075328662915877814966220383717014096594285660432889 = (355316693288136626981390561688921318384939419059788096073834654201 : Int) * 2750338156251561212494075328662915877814966220383717014096594285660432889 := rfl
  have hBridge19 : (q11EdgeS002G025082P00LogP2 * (q11EdgeS002G025082P00LogY ^ 2)) = q11EdgeS002G025082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 2 q11EdgeS002G025082P00LogP2 q11EdgeS002G025082P00LogP3 q11EdgeS002G025082P00LogP2_exact hBridge19
theorem q11EdgeS002G025082P00LogP4_exact : (q11EdgeS002G025082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P00LogP4 := by
  have hBridge1 : q11EdgeS002G025082P00LogP4 = N3.frac (2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601) (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281) := rfl
  have hBridge2 : q11EdgeS002G025082P00LogP3 = N3.frac (355316693288136626981390561688921318384939419059788096073834654201) (2750338156251561212494075328662915877814966220383717014096594285660432889) := rfl
  have hBridge3 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt4 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge8 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge10 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge9.trans hBridge8
  have hInt11 : (2750338156251561212494075328662915877814966220383717014096594285660432889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (355316693288136626981390561688921318384939419059788096073834654201 : Int) * (7082803674359009591401 : Int) * (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 : Int) = (2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601 : Int) * 2750338156251561212494075328662915877814966220383717014096594285660432889 * 1401077088859911128039529 := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogP3 * (q11EdgeS002G025082P00LogY ^ 2)) = N3.frac (2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601) (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601 : Int) * 3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 = (2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601 : Int) * 3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 := rfl
  have hBridge19 : (q11EdgeS002G025082P00LogP3 * (q11EdgeS002G025082P00LogY ^ 2)) = q11EdgeS002G025082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 3 q11EdgeS002G025082P00LogP3 q11EdgeS002G025082P00LogP4 q11EdgeS002G025082P00LogP3_exact hBridge19
theorem q11EdgeS002G025082P00LogP5_exact : (q11EdgeS002G025082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P00LogP5 := by
  have hBridge1 : q11EdgeS002G025082P00LogP5 = N3.frac (17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001) (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649) := rfl
  have hBridge2 : q11EdgeS002G025082P00LogP4 = N3.frac (2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601) (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281) := rfl
  have hBridge3 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt4 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge8 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge10 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge9.trans hBridge8
  have hInt11 : (3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2516638380782307343073088969572466936536510190565908082602013900004473446005935138125601 : Int) * (7082803674359009591401 : Int) * (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 : Int) = (17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001 : Int) * 3853435777341272765487386649710977084034133702801278656312717762620701711930388578066160043669281 * 1401077088859911128039529 := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogP4 * (q11EdgeS002G025082P00LogY ^ 2)) = N3.frac (17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001) (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001 : Int) * 5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 = (17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001 : Int) * 5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 := rfl
  have hBridge19 : (q11EdgeS002G025082P00LogP4 * (q11EdgeS002G025082P00LogY ^ 2)) = q11EdgeS002G025082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 4 q11EdgeS002G025082P00LogP4 q11EdgeS002G025082P00LogP5 q11EdgeS002G025082P00LogP4_exact hBridge19
theorem q11EdgeS002G025082P00LogP6_exact : (q11EdgeS002G025082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P00LogP6 := by
  have hBridge1 : q11EdgeS002G025082P00LogP6 = N3.frac (126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401) (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321) := rfl
  have hBridge2 : q11EdgeS002G025082P00LogP5 = N3.frac (17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001) (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649) := rfl
  have hBridge3 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hInt4 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge8 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge10 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge9.trans hBridge8
  have hInt11 : (5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17824855570437834760503983414183414625989450689424208628233378836446225506946606506044449445617454512027557001 : Int) * (7082803674359009591401 : Int) * (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 : Int) = (126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401 : Int) * 5398960581025939134604187755475593109405333426113840858496624980548713199074232953361621402940193130416285924025171008649 * 1401077088859911128039529 := rfl
  have hBridge15 : (q11EdgeS002G025082P00LogP5 * (q11EdgeS002G025082P00LogY ^ 2)) = N3.frac (126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401) (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401 : Int) * 7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 = (126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401 : Int) * 7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 := rfl
  have hBridge19 : (q11EdgeS002G025082P00LogP5 * (q11EdgeS002G025082P00LogY ^ 2)) = q11EdgeS002G025082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00LogY ^ 2) 5 q11EdgeS002G025082P00LogP5 q11EdgeS002G025082P00LogP6 q11EdgeS002G025082P00LogP5_exact hBridge19
def q11EdgeS002G025082P00LogPositive : QI := ⟨((105053894071 : Rat) / 68719476736), ((840431152569 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P00LogPositive_exact : logPos q11EdgeS002G025082P00LogArgument q11EdgeS002G025082P00LogK = q11EdgeS002G025082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G025082P00LogArgument q11EdgeS002G025082P00LogK q11EdgeS002G025082P00LogDown q11EdgeS002G025082P00LogUp q11EdgeS002G025082P00LogY q11EdgeS002G025082P00LogH0 q11EdgeS002G025082P00LogP6 q11EdgeS002G025082P00LogPositive
    q11EdgeS002G025082P00LogDown_exact q11EdgeS002G025082P00LogUp_exact q11EdgeS002G025082P00LogY_exact q11EdgeS002G025082P00LogH0_exact q11EdgeS002G025082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P00LogDown = N3.frac (633915208339) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P00LogUp = N3.frac (1267830416679) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P00LogY = N3.frac (84159394451) (1183671022227) := rfl
  have hBridge7 : q11EdgeS002G025082P00LogH0 = N3.frac (63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836) (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905) := rfl
  have hBridge8 : q11EdgeS002G025082P00LogP6 = N3.frac (126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401) (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (633915208339 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 633915208338 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G025082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1183671022227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1183671022226 rfl
  have hInt15 : (0 : Int) * 1183671022227 ≤ (84159394451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84159394451 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G025082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84159394451 : Int) * (63094336497587610662700183549914130603959004164332941394160065698111130116309633445001368148864292386870393591186965049836 : Int) * (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 : Int) = (5309981152924601535692798260127324764677316693699247640084182836919409285091887949549092156274937670655621747654326228918698796860036 : Int) * 1183671022227 * 62987873445302623237048857147215252943062223304661476682460624773068320655866051122552249700968919854856669113626995100905 := rfl
  have hBridge21 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0) = N3.frac (5309981152924601535692798260127324764677316693699247640084182836919409285091887949549092156274937670655621747654326228918698796860036) (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (5309981152924601535692798260127324764677316693699247640084182836919409285091887949549092156274937670655621747654326228918698796860036 : Int) * (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 : Int) = (10619962305849203071385596520254649529354633387398495280168365673838818570183775899098184312549875341311243495308652457837397593720072 : Int) * 1 * 74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) = N3.frac (10619962305849203071385596520254649529354633387398495280168365673838818570183775899098184312549875341311243495308652457837397593720072) (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8953713702601823673308617779327520985094029026560637264769692861837153390558769042508300587922420569187626784396774922117374209034774228787119928776035256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84159394451 : Int) * (126249952529215755945427249649653042601182285861243057743940498643795015172576137309001535029585116048531781230443938752981246948401 : Int) * (8953713702601823673308617779327520985094029026560637264769692861837153390558769042508300587922420569187626784396774922117374209034774228787119928776035256867 : Int) = (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851 : Int) * 1183671022227 * 7564359973733237138647441644351205323185064353292605702205212359618422917618225716950062624896089036245929633959518268251196202843050330872886321 := rfl
  have hBridge31 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) = N3.frac (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851) (8953713702601823673308617779327520985094029026560637264769692861837153390558769042508300587922420569187626784396774922117374209034774228787119928776035256867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1183671022227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (84159394451 : Int) * (84159394451 : Int) * (1401077088859911128039529 : Int) = (7082803674359009591401 : Int) * 1183671022227 * 1183671022227 := rfl
  have hBridge36 : (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) = N3.frac (7082803674359009591401) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G025082P00LogY ^ 2) = (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogY) := pow_two q11EdgeS002G025082P00LogY
  have hBridge38 : (q11EdgeS002G025082P00LogY ^ 2) = N3.frac (7082803674359009591401) (1401077088859911128039529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1401077088859911128039529 - (7082803674359009591401 : Int) * 1) * (1401077088859911128039529 : Int) = (1393994285185552118448128 : Int) * 1 * 1401077088859911128039529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2)) = N3.frac (1393994285185552118448128) (1401077088859911128039529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (8953713702601823673308617779327520985094029026560637264769692861837153390558769042508300587922420569187626784396774922117374209034774228787119928776035256867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1401077088859911128039529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8908450385675022013089785946881634387344152041503361990726536967566217624545424166826895223287906505883131691617677443989180439133941700489408018454721593344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1393994285185552118448128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851 : Int) * 1401077088859911128039529 * (8908450385675022013089785946881634387344152041503361990726536967566217624545424166826895223287906505883131691617677443989180439133941700489408018454721593344 : Int) = (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851 : Int) * 8953713702601823673308617779327520985094029026560637264769692861837153390558769042508300587922420569187626784396774922117374209034774228787119928776035256867 * (1393994285185552118448128 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))) = N3.frac (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851) (8908450385675022013089785946881634387344152041503361990726536967566217624545424166826895223287906505883131691617677443989180439133941700489408018454721593344) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8908450385675022013089785946881634387344152041503361990726536967566217624545424166826895223287906505883131691617677443989180439133941700489408018454721593344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851 : Int) * (4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 : Int) = (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851 : Int) * 1 * 8908450385675022013089785946881634387344152041503361990726536967566217624545424166826895223287906505883131691617677443989180439133941700489408018454721593344 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2)))) = N3.frac (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851) (4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G025082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G025082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G025082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G025082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1267830416679 : Int) * 549755813888 - (633915208339 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G025082P00LogUp - q11EdgeS002G025082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1267830416678 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (633915208339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1267830416678 : Int) = (1 : Int) * 1099511627776 * (633915208339 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G025082P00LogUp - q11EdgeS002G025082P00LogDown) / q11EdgeS002G025082P00LogDown) = N3.frac (1) (1267830416678) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((10619962305849203071385596520254649529354633387398495280168365673838818570183775899098184312549875341311243495308652457837397593720072 : Int) * 4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 - (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851 : Int) * 74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435) * (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) = (3172321449265611372331990040084931914255234353401267406948222116240074348481090891566368005554865662976996473661527358301656692279680990874602211456218762577 : Int) * 74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 * 4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) = N3.frac (3172321449265611372331990040084931914255234353401267406948222116240074348481090891566368005554865662976996473661527358301656692279680990874602211456218762577) (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G025082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3172321449265611372331990040084931914255234353401267406948222116240074348481090891566368005554865662976996473661527358301656692279680990874602211456218762577 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360) * (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 : Int) = (3246942309304199784712934212412580236653618164556331753504763569462498620201555415470901414086270870272317671230614536292485586163622311565712524003936145711751126627730049 : Int) * 22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) + ((q11EdgeS002G025082P00LogK : Rat) * L2.lo)) = N3.frac (3246942309304199784712934212412580236653618164556331753504763569462498620201555415470901414086270870272317671230614536292485586163622311565712524003936145711751126627730049) (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((10619962305849203071385596520254649529354633387398495280168365673838818570183775899098184312549875341311243495308652457837397593720072 : Int) * 4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 + (10625119554326293906295360332989201967565207074750194749857658580436775225496364977618197859519347736406996635982569571354233814136319802722851 : Int) * 74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435) * (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) = (3172321449265717623527533303023994867858564245420943059018969618187572925066895259318622969204641844955591667138891428268016517975394533212743574654245991087 : Int) * 74556920548906264418362264478186373477520832086695992158915492406814859010039187816217262256764436436954230000295163306670542362815435 * 4454225192837511006544892973440817193672076020751680995363268483783108812272712083413447611643953252941565845808838721994590219566970850244704009227360796672 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) = N3.frac (3172321449265717623527533303023994867858564245420943059018969618187572925066895259318622969204641844955591667138891428268016517975394533212743574654245991087) (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1267830416678 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3172321449265717623527533303023994867858564245420943059018969618187572925066895259318622969204641844955591667138891428268016517975394533212743574654245991087 : Int) * 1267830416678 + (1 : Int) * 22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360) * (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) = (3172321449283283952329253409496939931418663700295208316983096706993066747679832739381249853630647136831621385590416320630995066825632477793948138392340460207 : Int) * 22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 * 1267830416678 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) + ((q11EdgeS002G025082P00LogUp - q11EdgeS002G025082P00LogDown) / q11EdgeS002G025082P00LogDown)) = N3.frac (3172321449283283952329253409496939931418663700295208316983096706993066747679832739381249853630647136831621385590416320630995066825632477793948138392340460207) (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G025082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3172321449283283952329253409496939931418663700295208316983096706993066747679832739381249853630647136831621385590416320630995066825632477793948138392340460207 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360) * (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 : Int) = (3246942309305885173281984583710453078224365375691084893188639163693199037639335274313056196972633765731374467118116109364800233170996109377153166278009880580034116138483071 : Int) * 22271125964187555032724464867204085968360380103758404976816342418915544061363560417067238058219766264707829229044193609972951097834854251223520046136803983360 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) + ((q11EdgeS002G025082P00LogUp - q11EdgeS002G025082P00LogDown) / q11EdgeS002G025082P00LogDown)) + ((q11EdgeS002G025082P00LogK : Rat) * L2.hi)) = N3.frac (3246942309305885173281984583710453078224365375691084893188639163693199037639335274313056196972633765731374467118116109364800233170996109377153166278009880580034116138483071) (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1680862305136 : Int) * 2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 ≤ (3246942309304199784712934212412580236653618164556331753504763569462498620201555415470901414086270870272317671230614536292485586163622311565712524003936145711751126627730049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740907078277998712150595702426181731193252503143688448703382964584661502035721792789313335927619623981302258218866135876328935302737877917568209880507329857363755898241024 rfl
  have hInt114 : (3246942309304199784712934212412580236653618164556331753504763569462498620201555415470901414086270870272317671230614536292485586163622311565712524003936145711751126627730049 : Int) * 1099511627776 < ((1680862305136 : Int)+1) * 2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383033004671406484299109885647938405865041803016132582563434358996609103181597735510708604133927299151387144270242294029843921775323631331501008386628670142636244101758975 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) + ((q11EdgeS002G025082P00LogK : Rat) * L2.lo))) = N3.frac (1680862305136) 1099511627776 := root129_rdn_cert (1680862305136 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1680862305138 : Int)-1) * 2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 < (3246942309305885173281984583710453078224365375691084893188639163693199037639335274313056196972633765731374467118116109364800233170996109377153166278009880580034116138483071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 470071324320230635962247916066888373519734894728624090313256090619418691903514243218026214302129108750450038231044597094567584772883271038229539287050081036952830629380095 rfl
  have hInt118 : (3246942309305885173281984583710453078224365375691084893188639163693199037639335274313056196972633765731374467118116109364800233170996109377153166278009880580034116138483071 : Int) * 1099511627776 ≤ (1680862305138 : Int) * 2123940082949405196449705588074120137058294306159821031266817323581270605217319528300021940061546923132689402489108429906172857078061509249069218267136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1653868758629174560487457672007231763538559411431196940953561232961851913313805285081995725759417814382239364258063832811605272305178238210839678980085918963047169370619904 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) + ((q11EdgeS002G025082P00LogUp - q11EdgeS002G025082P00LogDown) / q11EdgeS002G025082P00LogDown)) + ((q11EdgeS002G025082P00LogK : Rat) * L2.hi))) = N3.frac (1680862305138) 1099511627776 := root129_rup_cert (1680862305138 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G025082P00LogPositive.lo = N3.frac (105053894071) (68719476736) := rfl
  have hBridge121 : q11EdgeS002G025082P00LogPositive.hi = N3.frac (840431152569) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1680862305136 : Int) * 68719476736 = (105053894071 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) - ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) + ((q11EdgeS002G025082P00LogK : Rat) * L2.lo))) = q11EdgeS002G025082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1680862305138 : Int) * 549755813888 = (840431152569 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogH0)) + ((2 : Rat) * ((q11EdgeS002G025082P00LogY * q11EdgeS002G025082P00LogP6) / ((1 : Rat) - (q11EdgeS002G025082P00LogY ^ 2))))) + ((q11EdgeS002G025082P00LogUp - q11EdgeS002G025082P00LogDown) / q11EdgeS002G025082P00LogDown)) + ((q11EdgeS002G025082P00LogK : Rat) * L2.hi))) = q11EdgeS002G025082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G025082P00LogValue : QI := ⟨((105053894071 : Rat) / 68719476736), ((840431152569 : Rat) / 549755813888)⟩
theorem q11EdgeS002G025082P00LogValue_exact : logI q11EdgeS002G025082P00LogArgument = q11EdgeS002G025082P00LogValue := by
  refine q11LogI082_exact q11EdgeS002G025082P00LogArgument q11EdgeS002G025082P00LogK q11EdgeS002G025082P00LogPositive q11EdgeS002G025082P00LogValue q11EdgeS002G025082P00LogK_exact q11EdgeS002G025082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P00LogArgument = N3.frac (116830104448492160962583547456140429883014001) (25329897560729137168116225845975250025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25329897560729137168116225845975250025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25329897560729137168116225845975250024999999 rfl
  have hInt7 : (0 : Int) * 25329897560729137168116225845975250025000000 < (116830104448492160962583547456140429883014001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116830104448492160962583547456140429883014000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G025082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P00LogPositive.lo = N3.frac (105053894071) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G025082P00LogPositive.hi = N3.frac (840431152569) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G025082P00LogValue.lo = N3.frac (105053894071) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G025082P00LogValue.hi = N3.frac (840431152569) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (105053894071 : Int) * 68719476736 = (105053894071 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G025082P00LogPositive.lo = q11EdgeS002G025082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (840431152569 : Int) * 549755813888 = (840431152569 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G025082P00LogPositive.hi = q11EdgeS002G025082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G025082P00AtanMagnitude : Rat := ((3589613589774257491917 : Rat) / 309510892550000000000)
def q11EdgeS002G025082P00AtanReduced : Rat := ((309510892550000000000 : Rat) / 3589613589774257491917)
def q11EdgeS002G025082P00AtanRatio : Rat := ((309510892550000000000 : Rat) / 3589613589774257491917)
def q11EdgeS002G025082P00AtanDown : Rat := ((47402153013 : Rat) / 549755813888)
def q11EdgeS002G025082P00AtanUp : Rat := ((94804306027 : Rat) / 1099511627776)
def q11EdgeS002G025082P00AtanIndex : Nat := 0
theorem q11EdgeS002G025082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G025082P00AtanArgument = q11EdgeS002G025082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G025082P00AtanArgument = N3.frac (3589613589774257491917) (309510892550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (0 : Int) * 309510892550000000000 ≤ (3589613589774257491917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3589613589774257491917 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G025082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G025082P00AtanMagnitude = N3.frac (3589613589774257491917) (309510892550000000000) := rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3589613589774257491917 : Int) * 309510892550000000000 = (3589613589774257491917 : Int) * 309510892550000000000 := rfl
  have hBridge11 : q11EdgeS002G025082P00AtanArgument = q11EdgeS002G025082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G025082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G025082P00AtanMagnitude = q11EdgeS002G025082P00AtanReduced := by
  have hBridge1 : q11EdgeS002G025082P00AtanMagnitude = N3.frac (3589613589774257491917) (309510892550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt5 : (1 : Int) * 309510892550000000000 < (3589613589774257491917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3280102697224257491916 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (309510892550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 309510892550000000000 * (3589613589774257491917 : Int) = (309510892550000000000 : Int) * 1 * (3589613589774257491917 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G025082P00AtanMagnitude) = N3.frac (309510892550000000000) (3589613589774257491917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G025082P00AtanReduced = N3.frac (309510892550000000000) (3589613589774257491917) := rfl
  have hInt14 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (309510892550000000000 : Int) * 3589613589774257491917 = (309510892550000000000 : Int) * 3589613589774257491917 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G025082P00AtanMagnitude) = q11EdgeS002G025082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G025082P00AtanIndex_exact : atIdx q11EdgeS002G025082P00AtanReduced = q11EdgeS002G025082P00AtanIndex := by
  have hBridge1 : q11EdgeS002G025082P00AtanReduced = N3.frac (309510892550000000000) (3589613589774257491917) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3589613589774257491917 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3589613589774257491916 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (309510892550000000000 : Int) * 8 < (1 : Int) * 3589613589774257491917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1113526449374257491916 rfl
  have hBridge13 : q11EdgeS002G025082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G025082P00AtanIndex]
theorem q11EdgeS002G025082P00AtanRatio_exact : (q11EdgeS002G025082P00AtanReduced - (q11EdgeS002G025082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G025082P00AtanReduced * ((q11EdgeS002G025082P00AtanIndex : Rat) / 4)) = q11EdgeS002G025082P00AtanRatio := by
  have hBridge1 : q11EdgeS002G025082P00AtanReduced = N3.frac (309510892550000000000) (3589613589774257491917) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G025082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G025082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G025082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((309510892550000000000 : Int) * 1 - (0 : Int) * 3589613589774257491917) * (3589613589774257491917 : Int) = (309510892550000000000 : Int) * 3589613589774257491917 * 1 := rfl
  have hBridge16 : (q11EdgeS002G025082P00AtanReduced - ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (309510892550000000000) (3589613589774257491917) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309510892550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3589613589774257491917 * 1 := rfl
  have hBridge22 : (q11EdgeS002G025082P00AtanReduced * ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G025082P00AtanReduced * ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (309510892550000000000 : Int) * 1 * (3589613589774257491917 : Int) = (309510892550000000000 : Int) * 3589613589774257491917 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P00AtanReduced - ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P00AtanReduced * ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (309510892550000000000) (3589613589774257491917) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G025082P00AtanRatio = N3.frac (309510892550000000000) (3589613589774257491917) := rfl
  have hInt35 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3589613589774257491917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (309510892550000000000 : Int) * 3589613589774257491917 = (309510892550000000000 : Int) * 3589613589774257491917 := rfl
  have hBridge38 : ((q11EdgeS002G025082P00AtanReduced - ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G025082P00AtanReduced * ((q11EdgeS002G025082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G025082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G025082P00AtanDown_exact : rdn q11EdgeS002G025082P00AtanRatio = q11EdgeS002G025082P00AtanDown := by
  have hBridge1 : q11EdgeS002G025082P00AtanRatio = N3.frac (309510892550000000000) (3589613589774257491917) := rfl
  have hInt2 : 0 < (3589613589774257491917 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94804306026 : Int) * 3589613589774257491917 ≤ (309510892550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2005999948177510608158 rfl
  have hInt4 : (309510892550000000000 : Int) * 1099511627776 < ((94804306026 : Int)+1) * 3589613589774257491917 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1583613641596746883758 rfl
  have hBridge5 : (rdn q11EdgeS002G025082P00AtanRatio) = N3.frac (94804306026) 1099511627776 := root129_rdn_cert (94804306026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94804306026 : Int) * 549755813888 = (47402153013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G025082P00AtanRatio) = q11EdgeS002G025082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G025082P00AtanUp_exact : rup q11EdgeS002G025082P00AtanRatio = q11EdgeS002G025082P00AtanUp := by
  have hBridge1 : q11EdgeS002G025082P00AtanRatio = N3.frac (309510892550000000000) (3589613589774257491917) := rfl
  have hInt2 : 0 < (3589613589774257491917 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94804306027 : Int)-1) * 3589613589774257491917 < (309510892550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2005999948177510608157 rfl
  have hInt4 : (309510892550000000000 : Int) * 1099511627776 ≤ (94804306027 : Int) * 3589613589774257491917 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1583613641596746883759 rfl
  have hBridge5 : (rup q11EdgeS002G025082P00AtanRatio) = N3.frac (94804306027) 1099511627776 := root129_rup_cert (94804306027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G025082P00AtanUp = N3.frac (94804306027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94804306027 : Int) * 1099511627776 = (94804306027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G025082P00AtanRatio) = q11EdgeS002G025082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G025082P00AtanH0 : Rat := ((968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G025082P00AtanH1 : Rat := ((3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G025082P00AtanH2 : Rat := ((2114514203559361236790354247070993138723621582104394731665822223036011493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G025082P00AtanH3 : Rat := ((999007612168261466217186497768844885567194512215 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G025082P00AtanH4 : Rat := ((3304323326947819445638463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G025082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G025082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G025082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G025082P00AtanP1 : Rat := ((2246964110267864978169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G025082P00AtanP2 : Rat := ((5048847712831858084615104675709478846592561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G025082P00AtanP3 : Rat := ((11344579608941181063119794617215518923824249735814593652302800809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G025082P00AtanP4 : Rat := ((25490863227367484519127335158132119153031111792150562580434992416407660705280340538721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G025082P00AtanP5 : Rat := ((57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G025082P00AtanP6 : Rat := ((128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G025082P00AtanH6_exact : hsum (-q11EdgeS002G025082P00AtanDown ^ 2) 6 0 = q11EdgeS002G025082P00AtanH6 := by
  have hBridge1 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge8 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (-2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G025082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G025082P00AtanH5_exact : hsum (-q11EdgeS002G025082P00AtanDown ^ 2) 5 1 = q11EdgeS002G025082P00AtanH5 := by
  have hBridge1 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge8 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (-2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2246964110267864978169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH6)) = q11EdgeS002G025082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P00AtanDown ^ 2) 5 0 q11EdgeS002G025082P00AtanH6 q11EdgeS002G025082P00AtanH5 q11EdgeS002G025082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c8197ab265bef6ed : q11EdgeS002G025082P00AtanH4 = N3.frac (3304323326947819445638463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanH4_exact : hsum (-q11EdgeS002G025082P00AtanDown ^ 2) 4 2 = q11EdgeS002G025082P00AtanH4 := by
  have hBridge1 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge8 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (-2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P00AtanH4 = N3.frac (3304323326947819445638463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c8197ab265bef6ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2246964110267864978169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2246964110267864978169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH5) = N3.frac (-2246964110267864978169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2246964110267864978169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3304323326947819445638463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH5)) = N3.frac (3304323326947819445638463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3304323326947819445638463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3304323326947819445638463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH5)) = q11EdgeS002G025082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P00AtanDown ^ 2) 4 1 q11EdgeS002G025082P00AtanH5 q11EdgeS002G025082P00AtanH4 q11EdgeS002G025082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a2edcb68770fc3b : q11EdgeS002G025082P00AtanH3 = N3.frac (999007612168261466217186497768844885567194512215) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanH3_exact : hsum (-q11EdgeS002G025082P00AtanDown ^ 2) 3 3 = q11EdgeS002G025082P00AtanH3 := by
  have hBridge1 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge8 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (-2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P00AtanH3 = N3.frac (999007612168261466217186497768844885567194512215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6a2edcb68770fc3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P00AtanH4 = N3.frac (3304323326947819445638463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c8197ab265bef6ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2246964110267864978169 : Int) * (3304323326947819445638463 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-824966213819184292549546389085670063751301583 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH4) = N3.frac (-824966213819184292549546389085670063751301583) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-824966213819184292549546389085670063751301583 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (999007612168261466217186497768844885567194512215 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH4)) = N3.frac (999007612168261466217186497768844885567194512215) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (999007612168261466217186497768844885567194512215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (999007612168261466217186497768844885567194512215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH4)) = q11EdgeS002G025082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P00AtanDown ^ 2) 3 2 q11EdgeS002G025082P00AtanH4 q11EdgeS002G025082P00AtanH3 q11EdgeS002G025082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6e1e3f27778787de : q11EdgeS002G025082P00AtanH2 = N3.frac (2114514203559361236790354247070993138723621582104394731665822223036011493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanH2_exact : hsum (-q11EdgeS002G025082P00AtanDown ^ 2) 2 4 = q11EdgeS002G025082P00AtanH2 := by
  have hBridge1 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge8 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (-2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P00AtanH2 = N3.frac (2114514203559361236790354247070993138723621582104394731665822223036011493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e1e3f27778787de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P00AtanH3 = N3.frac (999007612168261466217186497768844885567194512215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6a2edcb68770fc3b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2246964110267864978169 : Int) * (999007612168261466217186497768844885567194512215 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2244734250426481947910111702066140126263996264816865464847047578834335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH3) = N3.frac (-2244734250426481947910111702066140126263996264816865464847047578834335) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2244734250426481947910111702066140126263996264816865464847047578834335 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2114514203559361236790354247070993138723621582104394731665822223036011493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH3)) = N3.frac (2114514203559361236790354247070993138723621582104394731665822223036011493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2114514203559361236790354247070993138723621582104394731665822223036011493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2114514203559361236790354247070993138723621582104394731665822223036011493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH3)) = q11EdgeS002G025082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P00AtanDown ^ 2) 2 3 q11EdgeS002G025082P00AtanH3 q11EdgeS002G025082P00AtanH2 q11EdgeS002G025082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_276cd20614d7f19b : q11EdgeS002G025082P00AtanH1 = N3.frac (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanH1_exact : hsum (-q11EdgeS002G025082P00AtanDown ^ 2) 1 5 = q11EdgeS002G025082P00AtanH1 := by
  have hBridge1 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge8 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (-2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P00AtanH1 = N3.frac (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_276cd20614d7f19b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P00AtanH2 = N3.frac (2114514203559361236790354247070993138723621582104394731665822223036011493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6e1e3f27778787de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2246964110267864978169 : Int) * (2114514203559361236790354247070993138723621582104394731665822223036011493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-4751237526049523254567606307143027284789676913507344918941193984678957145095492497473278096317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH2) = N3.frac (-4751237526049523254567606307143027284789676913507344918941193984678957145095492497473278096317) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-4751237526049523254567606307143027284789676913507344918941193984678957145095492497473278096317 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH2)) = N3.frac (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH2)) = q11EdgeS002G025082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P00AtanDown ^ 2) 1 4 q11EdgeS002G025082P00AtanH2 q11EdgeS002G025082P00AtanH1 q11EdgeS002G025082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1453f5a284c7a0ca : q11EdgeS002G025082P00AtanH0 = N3.frac (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanH0_exact : hsum (-q11EdgeS002G025082P00AtanDown ^ 2) 0 6 = q11EdgeS002G025082P00AtanH0 := by
  have hBridge1 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge8 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (-2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G025082P00AtanH0 = N3.frac (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1453f5a284c7a0ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G025082P00AtanH1 = N3.frac (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_276cd20614d7f19b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2246964110267864978169 : Int) * (3198070540662282608838185293872623902997354567334912795046344461059848263039504974690550491768009 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2395316575657698582764665170226579230586648129663087118430946882351793146500219171959218293591872624721673314999198507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH1) = N3.frac (-2395316575657698582764665170226579230586648129663087118430946882351793146500219171959218293591872624721673314999198507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2395316575657698582764665170226579230586648129663087118430946882351793146500219171959218293591872624721673314999198507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH1)) = N3.frac (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G025082P00AtanDown ^ 2)) * q11EdgeS002G025082P00AtanH1)) = q11EdgeS002G025082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G025082P00AtanDown ^ 2) 0 5 q11EdgeS002G025082P00AtanH1 q11EdgeS002G025082P00AtanH0 q11EdgeS002G025082P00AtanH1_exact hBridge33
theorem q11EdgeS002G025082P00AtanP0_exact : (q11EdgeS002G025082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G025082P00AtanP0 := by
  have hBridge1 : q11EdgeS002G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G025082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_31e007bb0bb729be : q11EdgeS002G025082P00AtanP1 = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanP1_exact : (q11EdgeS002G025082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G025082P00AtanP1 := by
  have hBridge1 : q11EdgeS002G025082P00AtanP1 = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31e007bb0bb729be
  have hBridge2 : q11EdgeS002G025082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge10 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2246964110267864978169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00AtanP0 * (q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2246964110267864978169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2246964110267864978169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P00AtanP0 * (q11EdgeS002G025082P00AtanDown ^ 2)) = q11EdgeS002G025082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00AtanDown ^ 2) 0 q11EdgeS002G025082P00AtanP0 q11EdgeS002G025082P00AtanP1 q11EdgeS002G025082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2fe3938fa76b2c8f : q11EdgeS002G025082P00AtanP2 = N3.frac (5048847712831858084615104675709478846592561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanP2_exact : (q11EdgeS002G025082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G025082P00AtanP2 := by
  have hBridge1 : q11EdgeS002G025082P00AtanP2 = N3.frac (5048847712831858084615104675709478846592561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fe3938fa76b2c8f
  have hBridge2 : q11EdgeS002G025082P00AtanP1 = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_31e007bb0bb729be
  have hBridge3 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge10 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2246964110267864978169 : Int) * (2246964110267864978169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5048847712831858084615104675709478846592561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00AtanP1 * (q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (5048847712831858084615104675709478846592561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5048847712831858084615104675709478846592561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5048847712831858084615104675709478846592561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P00AtanP1 * (q11EdgeS002G025082P00AtanDown ^ 2)) = q11EdgeS002G025082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00AtanDown ^ 2) 1 q11EdgeS002G025082P00AtanP1 q11EdgeS002G025082P00AtanP2 q11EdgeS002G025082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5957bfd9e68eac9c : q11EdgeS002G025082P00AtanP3 = N3.frac (11344579608941181063119794617215518923824249735814593652302800809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanP3_exact : (q11EdgeS002G025082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G025082P00AtanP3 := by
  have hBridge1 : q11EdgeS002G025082P00AtanP3 = N3.frac (11344579608941181063119794617215518923824249735814593652302800809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5957bfd9e68eac9c
  have hBridge2 : q11EdgeS002G025082P00AtanP2 = N3.frac (5048847712831858084615104675709478846592561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2fe3938fa76b2c8f
  have hBridge3 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge10 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5048847712831858084615104675709478846592561 : Int) * (2246964110267864978169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (11344579608941181063119794617215518923824249735814593652302800809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00AtanP2 * (q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (11344579608941181063119794617215518923824249735814593652302800809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11344579608941181063119794617215518923824249735814593652302800809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (11344579608941181063119794617215518923824249735814593652302800809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P00AtanP2 * (q11EdgeS002G025082P00AtanDown ^ 2)) = q11EdgeS002G025082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00AtanDown ^ 2) 2 q11EdgeS002G025082P00AtanP2 q11EdgeS002G025082P00AtanP3 q11EdgeS002G025082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a86d873391d87bb3 : q11EdgeS002G025082P00AtanP4 = N3.frac (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanP4_exact : (q11EdgeS002G025082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G025082P00AtanP4 := by
  have hBridge1 : q11EdgeS002G025082P00AtanP4 = N3.frac (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a86d873391d87bb3
  have hBridge2 : q11EdgeS002G025082P00AtanP3 = N3.frac (11344579608941181063119794617215518923824249735814593652302800809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5957bfd9e68eac9c
  have hBridge3 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge10 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11344579608941181063119794617215518923824249735814593652302800809 : Int) * (2246964110267864978169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00AtanP3 * (q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P00AtanP3 * (q11EdgeS002G025082P00AtanDown ^ 2)) = q11EdgeS002G025082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00AtanDown ^ 2) 3 q11EdgeS002G025082P00AtanP3 q11EdgeS002G025082P00AtanP4 q11EdgeS002G025082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f15093c3ccfeec73 : q11EdgeS002G025082P00AtanP5 = N3.frac (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanP5_exact : (q11EdgeS002G025082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G025082P00AtanP5 := by
  have hBridge1 : q11EdgeS002G025082P00AtanP5 = N3.frac (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f15093c3ccfeec73
  have hBridge2 : q11EdgeS002G025082P00AtanP4 = N3.frac (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a86d873391d87bb3
  have hBridge3 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge10 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25490863227367484519127335158132119153031111792150562580434992416407660705280340538721 : Int) * (2246964110267864978169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00AtanP4 * (q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P00AtanP4 * (q11EdgeS002G025082P00AtanDown ^ 2)) = q11EdgeS002G025082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00AtanDown ^ 2) 4 q11EdgeS002G025082P00AtanP4 q11EdgeS002G025082P00AtanP5 q11EdgeS002G025082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1881c9c0d4d0ca88 : q11EdgeS002G025082P00AtanP6 = N3.frac (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanP6_exact : (q11EdgeS002G025082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G025082P00AtanP6 := by
  have hBridge1 : q11EdgeS002G025082P00AtanP6 = N3.frac (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1881c9c0d4d0ca88
  have hBridge2 : q11EdgeS002G025082P00AtanP5 = N3.frac (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f15093c3ccfeec73
  have hBridge3 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (47402153013 : Int) * (47402153013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2246964110267864978169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G025082P00AtanDown ^ 2) = (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanDown) := pow_two q11EdgeS002G025082P00AtanDown
  have hBridge10 : (q11EdgeS002G025082P00AtanDown ^ 2) = N3.frac (2246964110267864978169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57277054811641617017367486744320535470168712170104479364928625058959476283966931271308429864739386364181849 : Int) * (2246964110267864978169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G025082P00AtanP5 * (q11EdgeS002G025082P00AtanDown ^ 2)) = N3.frac (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G025082P00AtanP5 * (q11EdgeS002G025082P00AtanDown ^ 2)) = q11EdgeS002G025082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G025082P00AtanDown ^ 2) 5 q11EdgeS002G025082P00AtanP5 q11EdgeS002G025082P00AtanP6 q11EdgeS002G025082P00AtanP5_exact hBridge19
def q11EdgeS002G025082P00AtanSeries : QI := ⟨((180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Rat) / (5005 * 2 ^ 507)), ((180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G025082P00AtanShifted : QI := ⟨((180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Rat) / (5005 * 2 ^ 507)), ((180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G025082P00AtanPositive : QI := ⟨((59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719 : Rat) / (95462799072265625 * 2 ^ 507)), ((59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G025082P00AtanValue : QI := ⟨((1632538421079 : Rat) / 1099511627776), ((1632538421081 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_74ca5bad01b7efa1 : q11EdgeS002G025082P00AtanSeries.lo = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f3744195bd4d2ec : q11EdgeS002G025082P00AtanSeries.hi = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanSeries_exact : atser q11EdgeS002G025082P00AtanRatio = q11EdgeS002G025082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G025082P00AtanRatio q11EdgeS002G025082P00AtanDown q11EdgeS002G025082P00AtanUp q11EdgeS002G025082P00AtanH0 q11EdgeS002G025082P00AtanP6 q11EdgeS002G025082P00AtanSeries
    q11EdgeS002G025082P00AtanDown_exact q11EdgeS002G025082P00AtanUp_exact q11EdgeS002G025082P00AtanH0_exact q11EdgeS002G025082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P00AtanDown = N3.frac (47402153013) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G025082P00AtanUp = N3.frac (94804306027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G025082P00AtanH0 = N3.frac (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1453f5a284c7a0ca
  have hBridge7 : q11EdgeS002G025082P00AtanP6 = N3.frac (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1881c9c0d4d0ca88
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (47402153013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47402153013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G025082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (47402153013 : Int) * (968470116103502269207790882897312064926578127494605518779815002598262791303191050293288302226772448764753640366160747733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (45907568632056089910180421722804751268060647009998313133275035808995845401338347841174630629076456241479554901885525111394158869529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanH0) = N3.frac (45907568632056089910180421722804751268060647009998313133275035808995845401338347841174630629076456241479554901885525111394158869529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (47402153013 : Int) * (128699486503604040657094987544797990268068889009600112319422094198664294290131229446127189936228511645524087567755417265931054481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (6100632751938367111192689663673843526861886364857978550107232440937984498160462754055132297616817621154385215463953294199325956416801301253 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanP6) = N3.frac (6100632751938367111192689663673843526861886364857978550107232440937984498160462754055132297616817621154385215463953294199325956416801301253) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (6100632751938367111192689663673843526861886364857978550107232440937984498160462754055132297616817621154385215463953294199325956416801301253 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (6100632751938367111192689663673843526861886364857978550107232440937984498160462754055132297616817621154385215463953294199325956416801301253 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanP6) / (13 : Rat)) = N3.frac (6100632751938367111192689663673843526861886364857978550107232440937984498160462754055132297616817621154385215463953294199325956416801301253) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((45907568632056089910180421722804751268060647009998313133275035808995845401338347841174630629076456241479554901885525111394158869529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (6100632751938367111192689663673843526861886364857978550107232440937984498160462754055132297616817621154385215463953294199325956416801301253 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanH0) - ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanP6) / (13 : Rat))) = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((45907568632056089910180421722804751268060647009998313133275035808995845401338347841174630629076456241479554901885525111394158869529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (6100632751938367111192689663673843526861886364857978550107232440937984498160462754055132297616817621154385215463953294199325956416801301253 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180371246363827908545102875131403961587302719529994747756043343796736795520321687395734935496230621970596184275131631001858022175833691180827580330408143493 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanH0) + ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanP6) / (13 : Rat))) = N3.frac (180371246363827908545102875131403961587302719529994747756043343796736795520321687395734935496230621970596184275131631001858022175833691180827580330408143493) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94804306027 : Int) * 549755813888 - (47402153013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G025082P00AtanUp - q11EdgeS002G025082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((180371246363827908545102875131403961587302719529994747756043343796736795520321687395734935496230621970596184275131631001858022175833691180827580330408143493 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanH0) + ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P00AtanUp - q11EdgeS002G025082P00AtanDown)) = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G025082P00AtanSeries.lo = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74ca5bad01b7efa1
  have hBridge52 : q11EdgeS002G025082P00AtanSeries.hi = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3744195bd4d2ec
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanH0) - ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanP6) / (13 : Rat))) = q11EdgeS002G025082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanH0) + ((q11EdgeS002G025082P00AtanDown * q11EdgeS002G025082P00AtanP6) / (13 : Rat))) + (q11EdgeS002G025082P00AtanUp - q11EdgeS002G025082P00AtanDown)) = q11EdgeS002G025082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e3f1be02910bc53d : q11EdgeS002G025082P00AtanShifted.lo = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5648a65db90558f : q11EdgeS002G025082P00AtanShifted.hi = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanShifted_exact : atanS q11EdgeS002G025082P00AtanReduced = q11EdgeS002G025082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G025082P00AtanReduced q11EdgeS002G025082P00AtanRatio q11EdgeS002G025082P00AtanIndex q11EdgeS002G025082P00AtanSeries q11EdgeS002G025082P00AtanShifted
    q11EdgeS002G025082P00AtanIndex_exact q11EdgeS002G025082P00AtanRatio_exact q11EdgeS002G025082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P00AtanSeries.lo = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_74ca5bad01b7efa1
  have hBridge5 : q11EdgeS002G025082P00AtanSeries.hi = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2f3744195bd4d2ec
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G025082P00AtanSeries.lo) = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G025082P00AtanSeries.hi) = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G025082P00AtanShifted.lo = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3f1be02910bc53d
  have hBridge17 : q11EdgeS002G025082P00AtanShifted.hi = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5648a65db90558f
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G025082P00AtanSeries.lo) = q11EdgeS002G025082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G025082P00AtanSeries.hi) = q11EdgeS002G025082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G025082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9d4db391bbaf47e2 : q11EdgeS002G025082P00AtanPositive.lo = N3.frac (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7b2037c4a19a4ea1 : q11EdgeS002G025082P00AtanPositive.hi = N3.frac (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G025082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G025082P00AtanPositive_exact : atanP q11EdgeS002G025082P00AtanMagnitude = q11EdgeS002G025082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G025082P00AtanMagnitude q11EdgeS002G025082P00AtanReduced q11EdgeS002G025082P00AtanShifted q11EdgeS002G025082P00AtanPositive
    q11EdgeS002G025082P00AtanReduced_exact q11EdgeS002G025082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P00AtanMagnitude = N3.frac (3589613589774257491917) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (1 : Int) * 309510892550000000000 < (3589613589774257491917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3280102697224257491916 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G025082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G025082P00AtanShifted.lo = N3.frac (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e3f1be02910bc53d
  have hBridge24 : q11EdgeS002G025082P00AtanShifted.hi = N3.frac (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5648a65db90558f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (180371246365735178014625768334292742609655600067137293374212067015737049497729522546222353334206956448847255724796539911802192115725258211866989249836608133 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P00AtanShifted.hi) = N3.frac (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (180371246363823211057883882588728343216261690670479064103542403153253212951342165147671351939909999518727019325563342125242114931797157699841139393406178683 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P00AtanShifted.lo) = N3.frac (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G025082P00AtanPositive.lo = N3.frac (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d4db391bbaf47e2
  have hBridge46 : q11EdgeS002G025082P00AtanPositive.hi = N3.frac (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b2037c4a19a4ea1
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G025082P00AtanShifted.hi) = q11EdgeS002G025082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G025082P00AtanShifted.lo) = q11EdgeS002G025082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G025082P00AtanValue_exact : atanI q11EdgeS002G025082P00AtanArgument = q11EdgeS002G025082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G025082P00AtanArgument q11EdgeS002G025082P00AtanMagnitude q11EdgeS002G025082P00AtanPositive q11EdgeS002G025082P00AtanValue
    q11EdgeS002G025082P00AtanMagnitude_exact q11EdgeS002G025082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P00AtanArgument = N3.frac (3589613589774257491917) (309510892550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (309510892550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309510892549999999999 rfl
  have hInt7 : (0 : Int) * 309510892550000000000 ≤ (3589613589774257491917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3589613589774257491917 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G025082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G025082P00AtanPositive.lo = N3.frac (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d4db391bbaf47e2
  have hBridge10 : q11EdgeS002G025082P00AtanPositive.hi = N3.frac (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7b2037c4a19a4ea1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1632538421079 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32728713916065995314846731401728560072528475755110726288712330978450950021045795352424460681074783611036258754450938461716251111502114510446902242555571749133473697234944 rfl
  have hInt13 : (59388936774228031303053470036525885987563183257269605750462114069195464477278078741334309965871160723078666338929246482083794629302405798624441199586863317079884629264719 : Int) * 1099511627776 < ((1632538421079 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7269625909422749947399397584165321169767162527227016073015875313837012994104097585052997356257126317040371748621420316118544711281470431525532524497228250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G025082P00AtanPositive.lo) = N3.frac (1632538421079) 1099511627776 := root129_rdn_cert (1632538421079 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1632538421081 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32827227583122040452723005972683164016614013322781804546531511369179833961387518426067239504487844143874332601211724994665208583323971869209270829371143023354471207927807 rfl
  have hInt17 : (59388936774264499178862704856715883108066039676518880860230981784351428025558036251497360372726561008118993929089073408939755425859364968612741038083991032019544166381233 : Int) * 1099511627776 ≤ (1632538421081 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7171112242366704809523123013210717225681624959555937815196694923108129053762374511410218532844065784202297901860633783169587239459613072763163937681656976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G025082P00AtanPositive.hi) = N3.frac (1632538421081) 1099511627776 := root129_rup_cert (1632538421081 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G025082P00AtanValue.lo = N3.frac (1632538421079) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G025082P00AtanValue.hi = N3.frac (1632538421081) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632538421079 : Int) * 1099511627776 = (1632538421079 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G025082P00AtanPositive.lo) = q11EdgeS002G025082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632538421081 : Int) * 1099511627776 = (1632538421081 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G025082P00AtanPositive.hi) = q11EdgeS002G025082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G025082P00 : EV := ⟨⟨((-7911292207 : Rat) / 34359738368), ((-63290337655 : Rat) / 274877906944)⟩, ⟨((105053894071 : Rat) / 137438953472), ((840431152569 : Rat) / 1099511627776)⟩, ⟨((1632538421079 : Rat) / 1099511627776), ((1632538421081 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G025082P00AtU_exact : edge q11EdgeS002G025082P00U q11EdgeS002G025082Y = q11EdgeS002G025082P00 := by
  refine q11Edge082_exact q11EdgeS002G025082P00U q11EdgeS002G025082Y q11EdgeS002G025082P00LogArgument q11EdgeS002G025082P00AtanArgument q11EdgeS002G025082P00LogValue q11EdgeS002G025082P00AtanValue q11EdgeS002G025082P00
    q11EdgeS002G025082P00LogArgument_exact q11EdgeS002G025082P00AtanArgument_exact q11EdgeS002G025082P00LogValue_exact q11EdgeS002G025082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G025082P00U = N3.frac (10768840769322772475751) (5032881635875131245000) := rfl
  have hBridge5 : q11EdgeS002G025082Y = N3.frac (810945570000000) (4395529812991381) := rfl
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
  have hInt17 : 0 < (5032881635875131245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5032881635875131244999 rfl
  have hInt18 : (0 : Int) * 5032881635875131245000 ≤ (10768840769322772475751 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10768840769322772475751 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G025082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4395529812991381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4395529812991380 rfl
  have hInt22 : (0 : Int) * 4395529812991381 ≤ (810945570000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810945570000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G025082P00LogValue.lo = N3.frac (105053894071) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G025082P00LogValue.hi = N3.frac (840431152569) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (105053894071 : Int) * (137438953472 : Int) = (105053894071 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.lo) = N3.frac (105053894071) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (840431152569 : Int) * (1099511627776 : Int) = (840431152569 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.hi) = N3.frac (840431152569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G025082P00AtanValue.lo = N3.frac (1632538421079) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G025082P00AtanValue.hi = N3.frac (1632538421081) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((105053894071 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-32385059401 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.lo) - (1 : Rat)) = N3.frac (-32385059401) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10768840769322772475751 : Int) * (-32385059401 : Int) * (691713984983125409183448432640000 : Int) = (-348749547994428525169203967085151 : Int) * 5032881635875131245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.lo) - (1 : Rat))) = N3.frac (-348749547994428525169203967085151) (691713984983125409183448432640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (810945570000000 : Int) * (1632538421079 : Int) * (37757313590781954649751552 : Int) = (10342967190850075547109375 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.lo) = N3.frac (10342967190850075547109375) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (691713984983125409183448432640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-348749547994428525169203967085151 : Int) * 37757313590781954649751552 + (10342967190850075547109375 : Int) * 691713984983125409183448432640000) * (691713984983125409183448432640000 : Int) = (-159266389058055141146160217085151 : Int) * 691713984983125409183448432640000 * 37757313590781954649751552 := rfl
  have hBridge57 : ((q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.lo)) = N3.frac (-159266389058055141146160217085151) (691713984983125409183448432640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((840431152569 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-259080475207 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.hi) - (1 : Rat)) = N3.frac (-259080475207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5032881635875131245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10768840769322772475751 : Int) * (-259080475207 : Int) * (5533711879865003273467587461120000 : Int) = (-2789996383944659360584308964205457 : Int) * 5032881635875131245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2789996383944659360584308964205457) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4395529812991381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (810945570000000 : Int) * (1632538421081 : Int) * (37757313590781954649751552 : Int) = (10342967190862746571640625 : Int) * 4395529812991381 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.hi) = N3.frac (10342967190862746571640625) (37757313590781954649751552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (37757313590781954649751552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5533711879865003273467587461120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2789996383944659360584308964205457 : Int) * 37757313590781954649751552 + (10342967190862746571640625 : Int) * 5533711879865003273467587461120000) * (5533711879865003273467587461120000 : Int) = (-1274131112451815223044658964205457 : Int) * 5533711879865003273467587461120000 * 37757313590781954649751552 := rfl
  have hBridge77 : ((q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.hi)) = N3.frac (-1274131112451815223044658964205457) (5533711879865003273467587461120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (691713984983125409183448432640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-253161350624 : Int) * 691713984983125409183448432640000 ≤ (-159266389058055141146160217085151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 609358831274403573610383958605824 rfl
  have hInt80 : (-159266389058055141146160217085151 : Int) * 1099511627776 < ((-253161350624 : Int)+1) * 691713984983125409183448432640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82355153708721835573064474034175 rfl
  have hBridge81 : (rdn ((q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.lo))) = N3.frac (-253161350624) 1099511627776 := root129_rdn_cert (-253161350624 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5533711879865003273467587461120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-253161350620 : Int)-1) * 5533711879865003273467587461120000 < (-1274131112451815223044658964205457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2156065605831171247251380783546367 rfl
  have hInt84 : (-1274131112451815223044658964205457 : Int) * 1099511627776 ≤ (-253161350620 : Int) * 5533711879865003273467587461120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3377646274033832026216206677573632 rfl
  have hBridge85 : (rup ((q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.hi))) = N3.frac (-253161350620) 1099511627776 := root129_rup_cert (-253161350620 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G025082P00.g.lo = N3.frac (-7911292207) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-253161350624 : Int) * 34359738368 = (-7911292207 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.lo))) = q11EdgeS002G025082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G025082P00.g.hi = N3.frac (-63290337655) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-253161350620 : Int) * 274877906944 = (-63290337655 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G025082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G025082Y * q11EdgeS002G025082P00AtanValue.hi))) = q11EdgeS002G025082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G025082P00.l.lo = N3.frac (105053894071) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (105053894071 : Int) * 137438953472 = (105053894071 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.lo) = q11EdgeS002G025082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G025082P00.l.hi = N3.frac (840431152569) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (840431152569 : Int) * 1099511627776 = (840431152569 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G025082P00LogValue.hi) = q11EdgeS002G025082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G025082P00.a.lo = N3.frac (1632538421079) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1632538421079 : Int) * 1099511627776 = (1632538421079 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G025082P00AtanValue.lo = q11EdgeS002G025082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G025082P00.a.hi = N3.frac (1632538421081) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1632538421081 : Int) * 1099511627776 = (1632538421081 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G025082P00AtanValue.hi = q11EdgeS002G025082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G025082P00_exact : edge (q11EdgeS002G025082X - pinnedEdge 0) q11EdgeS002G025082Y = q11EdgeS002G025082P00 := by
  rw [q11EdgeS002G025082P00U_exact]
  exact q11EdgeS002G025082P00AtU_exact

end Li2Lean.P0.Q11Data
end
