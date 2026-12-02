/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G011.Coordinates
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
def q11EdgeS000G011082P02U : Rat := ((2382936765366379211269 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082P02LogArgument : Rat := ((5679025140696507022014063536020094536590361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082P02AtanArgument : Rat := ((2382936765366379211269 : Rat) / 25249019025000000000)
theorem q11EdgeS000G011082P02U_exact : q11EdgeS000G011082X - pinnedEdge 2 = q11EdgeS000G011082P02U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (16 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (2382936765366379211269 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 2) = N3.frac (2382936765366379211269) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P02U = N3.frac (2382936765366379211269) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2382936765366379211269 : Int) * 1250097254127377405000 = (2382936765366379211269 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 2) = q11EdgeS000G011082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P02LogArgument_exact : q11EdgeS000G011082P02U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P02LogArgument := by
  have hBridge1 : q11EdgeS000G011082P02U = N3.frac (2382936765366379211269) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2382936765366379211269 : Int) * (2382936765366379211269 : Int) * (1562743144776808804440516743304534025000000 : Int) = (5678387627734782210063438536020094536590361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082P02U * q11EdgeS000G011082P02U) = N3.frac (5678387627734782210063438536020094536590361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02U ^ 2) = (q11EdgeS000G011082P02U * q11EdgeS000G011082P02U) := pow_two q11EdgeS000G011082P02U
  have hBridge8 : (q11EdgeS000G011082P02U ^ 2) = N3.frac (5678387627734782210063438536020094536590361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt10 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5049803805000000 : Int) * (5049803805000000 : Int) * (62509725791072352177620669732181361 : Int) = (25500518468992478025000000000000 : Int) * 250019450825475481 * 250019450825475481 := rfl
  have hBridge14 : (q11EdgeS000G011082Y * q11EdgeS000G011082Y) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G011082Y ^ 2) = (q11EdgeS000G011082Y * q11EdgeS000G011082Y) := pow_two q11EdgeS000G011082Y
  have hBridge16 : (q11EdgeS000G011082Y ^ 2) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := hBridge15.trans hBridge14
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((5678387627734782210063438536020094536590361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (5679025140696507022014063536020094536590361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P02U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (5679025140696507022014063536020094536590361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P02LogArgument = N3.frac (5679025140696507022014063536020094536590361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5679025140696507022014063536020094536590361 : Int) * 1562743144776808804440516743304534025000000 = (5679025140696507022014063536020094536590361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082P02U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P02AtanArgument_exact : q11EdgeS000G011082P02U / q11EdgeS000G011082Y = q11EdgeS000G011082P02AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P02U = N3.frac (2382936765366379211269) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2382936765366379211269 : Int) * 250019450825475481 * (25249019025000000000 : Int) = (2382936765366379211269 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P02U / q11EdgeS000G011082Y) = N3.frac (2382936765366379211269) (25249019025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P02AtanArgument = N3.frac (2382936765366379211269) (25249019025000000000) := rfl
  have hInt10 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2382936765366379211269 : Int) * 25249019025000000000 = (2382936765366379211269 : Int) * 25249019025000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P02U / q11EdgeS000G011082Y) = q11EdgeS000G011082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P02LogK : Int := 2
def q11EdgeS000G011082P02LogDown : Rat := ((998909225341 : Rat) / 1099511627776)
def q11EdgeS000G011082P02LogUp : Rat := ((499454612671 : Rat) / 549755813888)
def q11EdgeS000G011082P02LogY : Rat := ((-100602402435 : Rat) / 2098420853117)
theorem q11EdgeS000G011082P02LogK_exact : logRed q11EdgeS000G011082P02LogArgument = q11EdgeS000G011082P02LogK := by
  have hBridge1 : q11EdgeS000G011082P02LogArgument = N3.frac (5679025140696507022014063536020094536590361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-301281609641885491724200324683690940756759 : Int) * 5679025140696507022014063536020094536590361 + (1094860560613844253155625782530888260693077 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P02LogArgument.num = (5679025140696507022014063536020094536590361 : Int) ∧ q11EdgeS000G011082P02LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (-301281609641885491724200324683690940756759) (1094860560613844253155625782530888260693077) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5679025140696507022014063536020094536590361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5679025140696507022014063536020094536590361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5679025140696507022014063536020094536590361 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562743144776808804440516743304534025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562743144776808804440516743304534025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562743144776808804440516743304534025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6250972579107235217762066973218136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5679025140696507022014063536020094536590361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (5679025140696507022014063536020094536590361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P02LogArgument / pow2z (2 : Int)) = N3.frac (5679025140696507022014063536020094536590361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6250972579107235217762066973218136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250972579107235217762066973218136099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5679025140696507022014063536020094536590361 : Int) * 3 ≤ (4 : Int) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7966814894339419805006077284812260790228917 rfl
  have hBridge42 : (q11EdgeS000G011082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250972579107235217762066973218136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250972579107235217762066973218136099999999 rfl
  have hInt45 : (2 : Int) * 6250972579107235217762066973218136100000000 ≤ (5679025140696507022014063536020094536590361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4535130263875050630518056661624011409771083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5679025140696507022014063536020094536590361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G011082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G011082P02LogDown_exact : rdn (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK) = q11EdgeS000G011082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogArgument = N3.frac (5679025140696507022014063536020094536590361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250972579107235217762066973218136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5679025140696507022014063536020094536590361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (5679025140696507022014063536020094536590361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK) = N3.frac (5679025140696507022014063536020094536590361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250972579107235217762066973218136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (998909225341 : Int) * 6250972579107235217762066973218136100000000 ≤ (5679025140696507022014063536020094536590361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4202685429117500581451627108965305921467136 rfl
  have hInt18 : (5679025140696507022014063536020094536590361 : Int) * 1099511627776 < ((998909225341 : Int)+1) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2048287149989734636310439864252830178532863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK)) = N3.frac (998909225341) 1099511627776 := root129_rdn_cert (998909225341 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P02LogDown = N3.frac (998909225341) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998909225341 : Int) * 1099511627776 = (998909225341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK)) = q11EdgeS000G011082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P02LogUp_exact : rup (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK) = q11EdgeS000G011082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P02LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogArgument = N3.frac (5679025140696507022014063536020094536590361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250972579107235217762066973218136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5679025140696507022014063536020094536590361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (5679025140696507022014063536020094536590361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK) = N3.frac (5679025140696507022014063536020094536590361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250972579107235217762066973218136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((998909225342 : Int)-1) * 6250972579107235217762066973218136100000000 < (5679025140696507022014063536020094536590361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4202685429117500581451627108965305921467135 rfl
  have hInt18 : (5679025140696507022014063536020094536590361 : Int) * 1099511627776 ≤ (998909225342 : Int) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2048287149989734636310439864252830178532864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK)) = N3.frac (998909225342) 1099511627776 := root129_rup_cert (998909225342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P02LogUp = N3.frac (499454612671) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (998909225342 : Int) * 549755813888 = (499454612671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P02LogArgument / pow2z q11EdgeS000G011082P02LogK)) = q11EdgeS000G011082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P02LogY_exact : logCoordinate q11EdgeS000G011082P02LogDown = q11EdgeS000G011082P02LogY := by
  have hBridge1 : q11EdgeS000G011082P02LogDown = N3.frac (998909225341) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((998909225341 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-100602402435 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P02LogDown - (1 : Rat)) = N3.frac (-100602402435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((998909225341 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2098420853117 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P02LogDown + (1 : Rat)) = N3.frac (2098420853117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-100602402435 : Int) * 1099511627776 * (2098420853117 : Int) = (-100602402435 : Int) * 1099511627776 * (2098420853117 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P02LogDown - (1 : Rat)) / (q11EdgeS000G011082P02LogDown + (1 : Rat))) = N3.frac (-100602402435) (2098420853117) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P02LogDown = ((q11EdgeS000G011082P02LogDown - (1 : Rat)) / (q11EdgeS000G011082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P02LogDown = N3.frac (-100602402435) (2098420853117) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt23 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-100602402435 : Int) * 2098420853117 = (-100602402435 : Int) * 2098420853117 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P02LogDown = q11EdgeS000G011082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P02LogH0 : Rat := ((127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348 : Rat) / 127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573)
def q11EdgeS000G011082P02LogH1 : Rat := ((28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837 : Rat) / 86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271)
def q11EdgeS000G011082P02LogH2 : Rat := ((6585063588831861215160598699907092980871239979923186346842719055232072693088 : Rat) / 32871255346358540676020942770883222360719131095559026520024819578603436191065)
def q11EdgeS000G011082P02LogH3 : Rat := ((213668350725010162852813782304211996313885211990631 : Rat) / 1493004438558314219368881913004772095914473944743517)
def q11EdgeS000G011082P02LogH4 : Rat := ((48528158435140302220135604 : Rat) / 435933637602831530772953211)
def q11EdgeS000G011082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P02LogP1 : Rat := ((10120843375693693929225 : Rat) / 4403370076796278088615689)
def q11EdgeS000G011082P02LogP2 : Rat := ((102431470635322925841230331536193619309100625 : Rat) / 19389668033224859991803661207854183063824336944721)
def q11EdgeS000G011082P02LogP3 : Rat := ((1036692871042071164327144670280665121893374719818513217357153265625 : Rat) / 85379884016515690067586864339956421716153587261192276675389141762606327769)
def q11EdgeS000G011082P02LogP4 : Rat := ((10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625 : Rat) / 375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841)
def q11EdgeS000G011082P02LogP5 : Rat := ((106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625 : Rat) / 1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449)
def q11EdgeS000G011082P02LogP6 : Rat := ((1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625 : Rat) / 7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361)
theorem q11EdgeS000G011082P02LogH6_exact : hsum (q11EdgeS000G011082P02LogY ^ 2) 6 0 = q11EdgeS000G011082P02LogH6 := by
  have hBridge1 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt2 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge6 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge8 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P02LogH5_exact : hsum (q11EdgeS000G011082P02LogY ^ 2) 5 1 = q11EdgeS000G011082P02LogH5 := by
  have hBridge1 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt2 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge6 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge8 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10120843375693693929225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4403370076796278088615689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH6)) = q11EdgeS000G011082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 5 0 q11EdgeS000G011082P02LogH6 q11EdgeS000G011082P02LogH5 q11EdgeS000G011082P02LogH6_exact hBridge32
theorem q11EdgeS000G011082P02LogH4_exact : hsum (q11EdgeS000G011082P02LogY ^ 2) 4 2 = q11EdgeS000G011082P02LogH4 := by
  have hBridge1 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt2 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge6 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge8 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogH4 = N3.frac (48528158435140302220135604) (435933637602831530772953211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48437070844759058974772579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10120843375693693929225 : Int) * (1 : Int) * (48437070844759058974772579 : Int) = (10120843375693693929225 : Int) * 4403370076796278088615689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH5) = N3.frac (10120843375693693929225) (48437070844759058974772579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48437070844759058974772579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (435933637602831530772953211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48437070844759058974772579 + (10120843375693693929225 : Int) * 9) * (435933637602831530772953211 : Int) = (48528158435140302220135604 : Int) * 9 * 48437070844759058974772579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH5)) = N3.frac (48528158435140302220135604) (435933637602831530772953211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (435933637602831530772953211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (435933637602831530772953211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48528158435140302220135604 : Int) * 435933637602831530772953211 = (48528158435140302220135604 : Int) * 435933637602831530772953211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH5)) = q11EdgeS000G011082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 4 1 q11EdgeS000G011082P02LogH5 q11EdgeS000G011082P02LogH4 q11EdgeS000G011082P02LogH5_exact hBridge32
theorem q11EdgeS000G011082P02LogH3_exact : hsum (q11EdgeS000G011082P02LogY ^ 2) 3 3 = q11EdgeS000G011082P02LogH3 := by
  have hBridge1 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt2 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge6 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge8 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogH3 = N3.frac (213668350725010162852813782304211996313885211990631) (1493004438558314219368881913004772095914473944743517) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P02LogH4 = N3.frac (48528158435140302220135604) (435933637602831530772953211) := rfl
  have hInt19 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (435933637602831530772953211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (213286348365473459909840273286396013702067706391931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10120843375693693929225 : Int) * (48528158435140302220135604 : Int) * (213286348365473459909840273286396013702067706391931 : Int) = (54571765648100420424787002545140373116786514100 : Int) * 4403370076796278088615689 * 435933637602831530772953211 := rfl
  have hBridge23 : ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH4) = N3.frac (54571765648100420424787002545140373116786514100) (213286348365473459909840273286396013702067706391931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213286348365473459909840273286396013702067706391931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1493004438558314219368881913004772095914473944743517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 213286348365473459909840273286396013702067706391931 + (54571765648100420424787002545140373116786514100 : Int) * 7) * (1493004438558314219368881913004772095914473944743517 : Int) = (213668350725010162852813782304211996313885211990631 : Int) * 7 * 213286348365473459909840273286396013702067706391931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH4)) = N3.frac (213668350725010162852813782304211996313885211990631) (1493004438558314219368881913004772095914473944743517) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1493004438558314219368881913004772095914473944743517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1493004438558314219368881913004772095914473944743517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (213668350725010162852813782304211996313885211990631 : Int) * 1493004438558314219368881913004772095914473944743517 = (213668350725010162852813782304211996313885211990631 : Int) * 1493004438558314219368881913004772095914473944743517 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH4)) = q11EdgeS000G011082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 3 2 q11EdgeS000G011082P02LogH4 q11EdgeS000G011082P02LogH3 q11EdgeS000G011082P02LogH4_exact hBridge32
theorem q11EdgeS000G011082P02LogH2_exact : hsum (q11EdgeS000G011082P02LogY ^ 2) 2 4 = q11EdgeS000G011082P02LogH2 := by
  have hBridge1 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt2 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge6 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge8 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogH2 = N3.frac (6585063588831861215160598699907092980871239979923186346842719055232072693088) (32871255346358540676020942770883222360719131095559026520024819578603436191065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P02LogH3 = N3.frac (213668350725010162852813782304211996313885211990631) (1493004438558314219368881913004772095914473944743517) := rfl
  have hInt19 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1493004438558314219368881913004772095914473944743517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6574251069271708135204188554176644472143826219111805304004963915720687238213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10120843375693693929225 : Int) * (213668350725010162852813782304211996313885211990631 : Int) * (6574251069271708135204188554176644472143826219111805304004963915720687238213 : Int) = (2162503912030615991282029146089701745482752162276208567551027902277090975 : Int) * 4403370076796278088615689 * 1493004438558314219368881913004772095914473944743517 := rfl
  have hBridge23 : ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH3) = N3.frac (2162503912030615991282029146089701745482752162276208567551027902277090975) (6574251069271708135204188554176644472143826219111805304004963915720687238213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6574251069271708135204188554176644472143826219111805304004963915720687238213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32871255346358540676020942770883222360719131095559026520024819578603436191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6574251069271708135204188554176644472143826219111805304004963915720687238213 + (2162503912030615991282029146089701745482752162276208567551027902277090975 : Int) * 5) * (32871255346358540676020942770883222360719131095559026520024819578603436191065 : Int) = (6585063588831861215160598699907092980871239979923186346842719055232072693088 : Int) * 5 * 6574251069271708135204188554176644472143826219111805304004963915720687238213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH3)) = N3.frac (6585063588831861215160598699907092980871239979923186346842719055232072693088) (32871255346358540676020942770883222360719131095559026520024819578603436191065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32871255346358540676020942770883222360719131095559026520024819578603436191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32871255346358540676020942770883222360719131095559026520024819578603436191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6585063588831861215160598699907092980871239979923186346842719055232072693088 : Int) * 32871255346358540676020942770883222360719131095559026520024819578603436191065 = (6585063588831861215160598699907092980871239979923186346842719055232072693088 : Int) * 32871255346358540676020942770883222360719131095559026520024819578603436191065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH3)) = q11EdgeS000G011082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 2 3 q11EdgeS000G011082P02LogH3 q11EdgeS000G011082P02LogH2 q11EdgeS000G011082P02LogH3_exact hBridge32
theorem q11EdgeS000G011082P02LogH1_exact : hsum (q11EdgeS000G011082P02LogY ^ 2) 1 5 = q11EdgeS000G011082P02LogH1 := by
  have hBridge1 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt2 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge6 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge8 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogH1 = N3.frac (28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837) (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P02LogH2 = N3.frac (6585063588831861215160598699907092980871239979923186346842719055232072693088) (32871255346358540676020942770883222360719131095559026520024819578603436191065) := rfl
  have hInt19 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32871255346358540676020942770883222360719131095559026520024819578603436191065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28948860435776974791483211402306406548295934462648062035161918668664319864038782118584402381752123757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10120843375693693929225 : Int) * (6585063588831861215160598699907092980871239979923186346842719055232072693088 : Int) * (28948860435776974791483211402306406548295934462648062035161918668664319864038782118584402381752123757 : Int) = (13329279440310137040702169709440590792500333770237740354560882113550996291572961878541808443739360 : Int) * 4403370076796278088615689 * 32871255346358540676020942770883222360719131095559026520024819578603436191065 := rfl
  have hBridge23 : ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH2) = N3.frac (13329279440310137040702169709440590792500333770237740354560882113550996291572961878541808443739360) (28948860435776974791483211402306406548295934462648062035161918668664319864038782118584402381752123757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28948860435776974791483211402306406548295934462648062035161918668664319864038782118584402381752123757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28948860435776974791483211402306406548295934462648062035161918668664319864038782118584402381752123757 + (13329279440310137040702169709440590792500333770237740354560882113550996291572961878541808443739360 : Int) * 3) * (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 : Int) = (28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837 : Int) * 3 * 28948860435776974791483211402306406548295934462648062035161918668664319864038782118584402381752123757 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH2)) = N3.frac (28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837) (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837 : Int) * 86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 = (28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837 : Int) * 86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH2)) = q11EdgeS000G011082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 1 4 q11EdgeS000G011082P02LogH2 q11EdgeS000G011082P02LogH1 q11EdgeS000G011082P02LogH2_exact hBridge32
theorem q11EdgeS000G011082P02LogH0_exact : hsum (q11EdgeS000G011082P02LogY ^ 2) 0 6 = q11EdgeS000G011082P02LogH0 := by
  have hBridge1 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt2 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge6 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge8 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P02LogH0 = N3.frac (127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348) (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P02LogH1 = N3.frac (28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837) (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271) := rfl
  have hInt19 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10120843375693693929225 : Int) * (28988848274097905202605317911434728320673435463958775256225601315004972852913501004220027807083341837 : Int) * (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) = (97797197674631118678044133392016619852692014033261854356719276085089737036569527551789379991434530899932061186984119828775 : Int) * 4403370076796278088615689 * 86846581307330924374449634206919219644887803387944186105485756005992959592116346355753207145256371271 := rfl
  have hBridge23 : ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH1) = N3.frac (97797197674631118678044133392016619852692014033261854356719276085089737036569527551789379991434530899932061186984119828775) (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 + (97797197674631118678044133392016619852692014033261854356719276085089737036569527551789379991434530899932061186984119828775 : Int) * 1) * (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) = (127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348 : Int) * 1 * 127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH1)) = N3.frac (127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348) (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348 : Int) * 127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 = (127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348 : Int) * 127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P02LogY ^ 2) * q11EdgeS000G011082P02LogH1)) = q11EdgeS000G011082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 0 5 q11EdgeS000G011082P02LogH1 q11EdgeS000G011082P02LogH0 q11EdgeS000G011082P02LogH1_exact hBridge32
theorem q11EdgeS000G011082P02LogP0_exact : (q11EdgeS000G011082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P02LogP0 := by
  have hBridge1 : q11EdgeS000G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P02LogP1_exact : (q11EdgeS000G011082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P02LogP1 := by
  have hBridge1 : q11EdgeS000G011082P02LogP1 = N3.frac (10120843375693693929225) (4403370076796278088615689) := rfl
  have hBridge2 : q11EdgeS000G011082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt4 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge8 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge10 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10120843375693693929225 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 1 * 4403370076796278088615689 := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogP0 * (q11EdgeS000G011082P02LogY ^ 2)) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10120843375693693929225 : Int) * 4403370076796278088615689 = (10120843375693693929225 : Int) * 4403370076796278088615689 := rfl
  have hBridge19 : (q11EdgeS000G011082P02LogP0 * (q11EdgeS000G011082P02LogY ^ 2)) = q11EdgeS000G011082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 0 q11EdgeS000G011082P02LogP0 q11EdgeS000G011082P02LogP1 q11EdgeS000G011082P02LogP0_exact hBridge19
theorem q11EdgeS000G011082P02LogP2_exact : (q11EdgeS000G011082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P02LogP2 := by
  have hBridge1 : q11EdgeS000G011082P02LogP2 = N3.frac (102431470635322925841230331536193619309100625) (19389668033224859991803661207854183063824336944721) := rfl
  have hBridge2 : q11EdgeS000G011082P02LogP1 = N3.frac (10120843375693693929225) (4403370076796278088615689) := rfl
  have hBridge3 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt4 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge8 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge10 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge9.trans hBridge8
  have hInt11 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19389668033224859991803661207854183063824336944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10120843375693693929225 : Int) * (10120843375693693929225 : Int) * (19389668033224859991803661207854183063824336944721 : Int) = (102431470635322925841230331536193619309100625 : Int) * 4403370076796278088615689 * 4403370076796278088615689 := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogP1 * (q11EdgeS000G011082P02LogY ^ 2)) = N3.frac (102431470635322925841230331536193619309100625) (19389668033224859991803661207854183063824336944721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19389668033224859991803661207854183063824336944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19389668033224859991803661207854183063824336944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102431470635322925841230331536193619309100625 : Int) * 19389668033224859991803661207854183063824336944721 = (102431470635322925841230331536193619309100625 : Int) * 19389668033224859991803661207854183063824336944721 := rfl
  have hBridge19 : (q11EdgeS000G011082P02LogP1 * (q11EdgeS000G011082P02LogY ^ 2)) = q11EdgeS000G011082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 1 q11EdgeS000G011082P02LogP1 q11EdgeS000G011082P02LogP2 q11EdgeS000G011082P02LogP1_exact hBridge19
theorem q11EdgeS000G011082P02LogP3_exact : (q11EdgeS000G011082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P02LogP3 := by
  have hBridge1 : q11EdgeS000G011082P02LogP3 = N3.frac (1036692871042071164327144670280665121893374719818513217357153265625) (85379884016515690067586864339956421716153587261192276675389141762606327769) := rfl
  have hBridge2 : q11EdgeS000G011082P02LogP2 = N3.frac (102431470635322925841230331536193619309100625) (19389668033224859991803661207854183063824336944721) := rfl
  have hBridge3 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt4 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge8 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge10 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge9.trans hBridge8
  have hInt11 : (19389668033224859991803661207854183063824336944721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85379884016515690067586864339956421716153587261192276675389141762606327769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102431470635322925841230331536193619309100625 : Int) * (10120843375693693929225 : Int) * (85379884016515690067586864339956421716153587261192276675389141762606327769 : Int) = (1036692871042071164327144670280665121893374719818513217357153265625 : Int) * 19389668033224859991803661207854183063824336944721 * 4403370076796278088615689 := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogP2 * (q11EdgeS000G011082P02LogY ^ 2)) = N3.frac (1036692871042071164327144670280665121893374719818513217357153265625) (85379884016515690067586864339956421716153587261192276675389141762606327769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85379884016515690067586864339956421716153587261192276675389141762606327769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85379884016515690067586864339956421716153587261192276675389141762606327769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1036692871042071164327144670280665121893374719818513217357153265625 : Int) * 85379884016515690067586864339956421716153587261192276675389141762606327769 = (1036692871042071164327144670280665121893374719818513217357153265625 : Int) * 85379884016515690067586864339956421716153587261192276675389141762606327769 := rfl
  have hBridge19 : (q11EdgeS000G011082P02LogP2 * (q11EdgeS000G011082P02LogY ^ 2)) = q11EdgeS000G011082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 2 q11EdgeS000G011082P02LogP2 q11EdgeS000G011082P02LogP3 q11EdgeS000G011082P02LogP2_exact hBridge19
theorem q11EdgeS000G011082P02LogP4_exact : (q11EdgeS000G011082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P02LogP4 := by
  have hBridge1 : q11EdgeS000G011082P02LogP4 = N3.frac (10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625) (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841) := rfl
  have hBridge2 : q11EdgeS000G011082P02LogP3 = N3.frac (1036692871042071164327144670280665121893374719818513217357153265625) (85379884016515690067586864339956421716153587261192276675389141762606327769) := rfl
  have hBridge3 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt4 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge8 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge10 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge9.trans hBridge8
  have hInt11 : (85379884016515690067586864339956421716153587261192276675389141762606327769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1036692871042071164327144670280665121893374719818513217357153265625 : Int) * (10120843375693693929225 : Int) * (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 : Int) = (10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625 : Int) * 85379884016515690067586864339956421716153587261192276675389141762606327769 * 4403370076796278088615689 := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogP3 * (q11EdgeS000G011082P02LogY ^ 2)) = N3.frac (10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625) (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625 : Int) * 375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 = (10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625 : Int) * 375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 := rfl
  have hBridge19 : (q11EdgeS000G011082P02LogP3 * (q11EdgeS000G011082P02LogY ^ 2)) = q11EdgeS000G011082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 3 q11EdgeS000G011082P02LogP3 q11EdgeS000G011082P02LogP4 q11EdgeS000G011082P02LogP3_exact hBridge19
theorem q11EdgeS000G011082P02LogP5_exact : (q11EdgeS000G011082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P02LogP5 := by
  have hBridge1 : q11EdgeS000G011082P02LogP5 = N3.frac (106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625) (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449) := rfl
  have hBridge2 : q11EdgeS000G011082P02LogP4 = N3.frac (10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625) (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841) := rfl
  have hBridge3 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt4 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge8 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge10 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge9.trans hBridge8
  have hInt11 : (375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10492206176515022840871639035140796629160140661420309379125267549906476603366946375390625 : Int) * (10120843375693693929225 : Int) * (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 : Int) = (106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625 : Int) * 375959226438662010279002745484498786341505642372052753703401541151484673558945222319277953009767841 * 4403370076796278088615689 := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogP4 * (q11EdgeS000G011082P02LogY ^ 2)) = N3.frac (106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625) (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625 : Int) * 1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 = (106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625 : Int) * 1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 := rfl
  have hBridge19 : (q11EdgeS000G011082P02LogP4 * (q11EdgeS000G011082P02LogY ^ 2)) = q11EdgeS000G011082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 4 q11EdgeS000G011082P02LogP4 q11EdgeS000G011082P02LogP5 q11EdgeS000G011082P02LogP4_exact hBridge19
theorem q11EdgeS000G011082P02LogP6_exact : (q11EdgeS000G011082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P02LogP6 := by
  have hBridge1 : q11EdgeS000G011082P02LogP6 = N3.frac (1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625) (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361) := rfl
  have hBridge2 : q11EdgeS000G011082P02LogP5 = N3.frac (106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625) (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449) := rfl
  have hBridge3 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hInt4 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge8 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge10 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge9.trans hBridge8
  have hInt11 : (1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106189975377994529235834927265920992962610448491982589457344672159993972640952874453617618963993969500478515625 : Int) * (10120843375693693929225 : Int) * (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 : Int) = (1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625 : Int) * 1655487607795480439766575895578280104802319710997194955564001744519216480681338939776713360313708845714231621365998960257449 * 4403370076796278088615689 := rfl
  have hBridge15 : (q11EdgeS000G011082P02LogP5 * (q11EdgeS000G011082P02LogY ^ 2)) = N3.frac (1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625) (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625 : Int) * 7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 = (1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625 : Int) * 7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 := rfl
  have hBridge19 : (q11EdgeS000G011082P02LogP5 * (q11EdgeS000G011082P02LogY ^ 2)) = q11EdgeS000G011082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02LogY ^ 2) 5 q11EdgeS000G011082P02LogP5 q11EdgeS000G011082P02LogP6 q11EdgeS000G011082P02LogP5_exact hBridge19
def q11EdgeS000G011082P02LogPositive : QI := ⟨((354685102109 : Rat) / 274877906944), ((709370204219 : Rat) / 549755813888)⟩
theorem q11EdgeS000G011082P02LogPositive_exact : logPos q11EdgeS000G011082P02LogArgument q11EdgeS000G011082P02LogK = q11EdgeS000G011082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P02LogArgument q11EdgeS000G011082P02LogK q11EdgeS000G011082P02LogDown q11EdgeS000G011082P02LogUp q11EdgeS000G011082P02LogY q11EdgeS000G011082P02LogH0 q11EdgeS000G011082P02LogP6 q11EdgeS000G011082P02LogPositive
    q11EdgeS000G011082P02LogDown_exact q11EdgeS000G011082P02LogUp_exact q11EdgeS000G011082P02LogY_exact q11EdgeS000G011082P02LogH0_exact q11EdgeS000G011082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P02LogDown = N3.frac (998909225341) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P02LogUp = N3.frac (499454612671) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082P02LogY = N3.frac (-100602402435) (2098420853117) := rfl
  have hBridge7 : q11EdgeS000G011082P02LogH0 = N3.frac (127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348) (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573) := rfl
  have hBridge8 : q11EdgeS000G011082P02LogP6 = N3.frac (1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625) (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (998909225341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 998909225340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2098420853117 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2098420853116 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-100602402435 : Int) * 1 < (0 : Int) * 2098420853117 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100602402434 rfl
  have hBridge16 : q11EdgeS000G011082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082P02LogY) = N3.frac (100602402435) (2098420853117) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-100602402435) (2098420853117))
  have hInt18 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-100602402435 : Int) * (127570342997926624980704388092919584689631309760817273432784853604064758749499667890358718124147015650895766906368904059652348 : Int) * (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 : Int) = (-12833882985048398696910146960694318233039353596333882936384455765048683011518352944004715217236166359615659410552479450779050759688667380 : Int) * 2098420853117 * 127472545800251993862026343959527568069778617746784011578428134327979669012463098362806928744155581119995834845181919939823573 := rfl
  have hBridge22 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0) = N3.frac (-12833882985048398696910146960694318233039353596333882936384455765048683011518352944004715217236166359615659410552479450779050759688667380) (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12833882985048398696910146960694318233039353596333882936384455765048683011518352944004715217236166359615659410552479450779050759688667380 : Int) * (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 : Int) = (-25667765970096797393820293921388636466078707192667765872768911530097366023036705888009430434472332719231318821104958901558101519377334760 : Int) * 1 * 267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) = N3.frac (-25667765970096797393820293921388636466078707192667765872768911530097366023036705888009430434472332719231318821104958901558101519377334760) (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15296910102943102583004292158616933935389870507075243139370559513971892084349203392647538848731293039774957896612340820870488326826780572287497503664867809464237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100602402435 : Int) * (1074732108869452393267010765799063812267646400372507546652154548712977424208904839834722373302800860873691894695106986396601806640625 : Int) * (15296910102943102583004292158616933935389870507075243139370559513971892084349203392647538848731293039774957896612340820870488326826780572287497503664867809464237 : Int) = (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875 : Int) * 2098420853117 * 7289724594673671404573805292947019105950082393543142844151869377751615093748910827602663116454352855761388400808204500804171335707124011319460517361 := rfl
  have hBridge32 : ((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) = N3.frac (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875) (15296910102943102583004292158616933935389870507075243139370559513971892084349203392647538848731293039774957896612340820870488326826780572287497503664867809464237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2098420853117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-100602402435 : Int) * (-100602402435 : Int) * (4403370076796278088615689 : Int) = (10120843375693693929225 : Int) * 2098420853117 * 2098420853117 := rfl
  have hBridge37 : (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) = N3.frac (10120843375693693929225) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082P02LogY ^ 2) = (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogY) := pow_two q11EdgeS000G011082P02LogY
  have hBridge39 : (q11EdgeS000G011082P02LogY ^ 2) = N3.frac (10120843375693693929225) (4403370076796278088615689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4403370076796278088615689 - (10120843375693693929225 : Int) * 1) * (4403370076796278088615689 : Int) = (4393249233420584394686464 : Int) * 1 * 4403370076796278088615689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2)) = N3.frac (4393249233420584394686464) (4403370076796278088615689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (15296910102943102583004292158616933935389870507075243139370559513971892084349203392647538848731293039774957896612340820870488326826780572287497503664867809464237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4403370076796278088615689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (15261751206783142989632752322324386408305035645463320699875717334763953464454507119723205106947827890057535240193928442671798736349340801920069533174739146637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4393249233420584394686464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875 : Int) * 4403370076796278088615689 * (15261751206783142989632752322324386408305035645463320699875717334763953464454507119723205106947827890057535240193928442671798736349340801920069533174739146637312 : Int) = (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875 : Int) * 15296910102943102583004292158616933935389870507075243139370559513971892084349203392647538848731293039774957896612340820870488326826780572287497503664867809464237 * (4393249233420584394686464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))) = N3.frac (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875) (15261751206783142989632752322324386408305035645463320699875717334763953464454507119723205106947827890057535240193928442671798736349340801920069533174739146637312) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15261751206783142989632752322324386408305035645463320699875717334763953464454507119723205106947827890057535240193928442671798736349340801920069533174739146637312 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875 : Int) * (7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 : Int) = (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875 : Int) * 1 * 15261751206783142989632752322324386408305035645463320699875717334763953464454507119723205106947827890057535240193928442671798736349340801920069533174739146637312 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2)))) = N3.frac (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875) (7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G011082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G011082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G011082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((499454612671 : Int) * 1099511627776 - (998909225341 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G011082P02LogUp - q11EdgeS000G011082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (998909225341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (998909225341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (998909225341 : Int) = (1 : Int) * 1099511627776 * (998909225341 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082P02LogUp - q11EdgeS000G011082P02LogDown) / q11EdgeS000G011082P02LogDown) = N3.frac (1) (998909225341) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-25667765970096797393820293921388636466078707192667765872768911530097366023036705888009430434472332719231318821104958901558101519377334760 : Int) * 7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 - (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875 : Int) * 267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041) * (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) = (-56382446585873367275110866806214158524919357442832997679792820429211129457861502950652920278872117948119851674339626850897164261318352086863028683716087668328695 : Int) * 267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 * 7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) = N3.frac (-56382446585873367275110866806214158524919357442832997679792820429211129457861502950652920278872117948119851674339626850897164261318352086863028683716087668328695) (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56382446585873367275110866806214158524919357442832997679792820429211129457861502950652920278872117948119851674339626850897164261318352086863028683716087668328695 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512) * (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 : Int) = (361524972680609546822337317891667021643225393758923437513018359783902539579351201703782461870321987139413986527106329297359870792687214724724533586995531691912623982269010364829 : Int) * 587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) + ((q11EdgeS000G011082P02LogK : Rat) * L2.lo)) = N3.frac (361524972680609546822337317891667021643225393758923437513018359783902539579351201703782461870321987139413986527106329297359870792687214724724533586995531691912623982269010364829) (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-25667765970096797393820293921388636466078707192667765872768911530097366023036705888009430434472332719231318821104958901558101519377334760 : Int) * 7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 + (108120632126300882545521701470394951987995053100554138118374588869438766137333956207671959085506672318279597694314794670851005468108211669921875 : Int) * 267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041) * (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) = (-56382446585873350624533519355878246514577331002010391528554642943873859228174817057082935129442861966638152506312089835839119336839972775808186595051490500359945 : Int) * 267491048307160644433533568281880319109265136037531541859540771390393770532164103771962401398069583961598558103313280057188575357127127041 * 7630875603391571494816376161162193204152517822731660349937858667381976732227253559861602553473913945028767620096964221335899368174670400960034766587369573318656 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) = N3.frac (-56382446585873350624533519355878246514577331002010391528554642943873859228174817057082935129442861966638152506312089835839119336839972775808186595051490500359945) (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (998909225341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56382446585873350624533519355878246514577331002010391528554642943873859228174817057082935129442861966638152506312089835839119336839972775808186595051490500359945 : Int) * 998909225341 + (1 : Int) * 587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512) * (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) = (-56382446585285131588654089657082567220375035255470698672299058175436005717160235966268075178438328843696029733500625169248662337370858438085976019099857987778313 : Int) * 587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 * 998909225341 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) + ((q11EdgeS000G011082P02LogUp - q11EdgeS000G011082P02LogDown) / q11EdgeS000G011082P02LogDown)) = N3.frac (-56382446585285131588654089657082567220375035255470698672299058175436005717160235966268075178438328843696029733500625169248662337370858438085976019099857987778313) (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56382446585285131588654089657082567220375035255470698672299058175436005717160235966268075178438328843696029733500625169248662337370858438085976019099857987778313 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512) * (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 : Int) = (361524972680890039455981389466857514900150044006583729547612537982943810519460310256315454003079548895854391769107855380916490502389909683822768320250502682235799104556023854691 : Int) * 587577421461151005100860964409488876719743872350337846945215117388412208381498524109343396617491373767215106747466245042864251349449620873922677027227457145536512 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) + ((q11EdgeS000G011082P02LogUp - q11EdgeS000G011082P02LogDown) / q11EdgeS000G011082P02LogDown)) + ((q11EdgeS000G011082P02LogK : Rat) * L2.hi)) = N3.frac (361524972680890039455981389466857514900150044006583729547612537982943810519460310256315454003079548895854391769107855380916490502389909683822768320250502682235799104556023854691) (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1418740408436 : Int) * 280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 ≤ (361524972680609546822337317891667021643225393758923437513018359783902539579351201703782461870321987139413986527106329297359870792687214724724533586995531691912623982269010364829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90658509392143873280628222401297936281988104390557033740398504484563002272897151776396641520771790262826993362788471892260108047589669068870981342467829092014948153749409890304 rfl
  have hInt115 : (361524972680609546822337317891667021643225393758923437513018359783902539579351201703782461870321987139413986527106329297359870792687214724724533586995531691912623982269010364829 : Int) * 1099511627776 < ((1418740408436 : Int)+1) * 280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 189520238481711243134806121131974271321344354272590819607959228950310678023761614068589032678089986931775547009805524652989950770011354068184738522962743963985051846250590109695 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) + ((q11EdgeS000G011082P02LogK : Rat) * L2.lo))) = N3.frac (1418740408436) 1099511627776 := root129_rdn_cert (1418740408436 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1418740408438 : Int)-1) * 280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 < (361524972680890039455981389466857514900150044006583729547612537982943810519460310256315454003079548895854391769107855380916490502389909683822768320250502682235799104556023854691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118884673715459117115145497069599706263104876163580955592920705012901073616071773763479585718545632238405601397655599822424764722078458581129573890930279038517006257587503497215 rfl
  have hInt119 : (361524972680890039455981389466857514900150044006583729547612537982943810519460310256315454003079548895854391769107855380916490502389909683822768320250502682235799104556023854691 : Int) * 1099511627776 ≤ (1418740408438 : Int) * 280178747873855116415434343533272207603332458663147853348357733434873680296658765844985674198861777194602540372593996545250058817601023137055719865430573056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161294074158395999300288846463672501340227582499566897755437028421972606680586992081506088480316144956196938974938396722825294095522564555926145974500294017482993742412496502784 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) + ((q11EdgeS000G011082P02LogUp - q11EdgeS000G011082P02LogDown) / q11EdgeS000G011082P02LogDown)) + ((q11EdgeS000G011082P02LogK : Rat) * L2.hi))) = N3.frac (1418740408438) 1099511627776 := root129_rup_cert (1418740408438 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082P02LogPositive.lo = N3.frac (354685102109) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G011082P02LogPositive.hi = N3.frac (709370204219) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1418740408436 : Int) * 274877906944 = (354685102109 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) + ((q11EdgeS000G011082P02LogK : Rat) * L2.lo))) = q11EdgeS000G011082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1418740408438 : Int) * 549755813888 = (709370204219 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082P02LogY * q11EdgeS000G011082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P02LogY) * q11EdgeS000G011082P02LogP6) / ((1 : Rat) - (q11EdgeS000G011082P02LogY ^ 2))))) + ((q11EdgeS000G011082P02LogUp - q11EdgeS000G011082P02LogDown) / q11EdgeS000G011082P02LogDown)) + ((q11EdgeS000G011082P02LogK : Rat) * L2.hi))) = q11EdgeS000G011082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082P02LogValue : QI := ⟨((354685102109 : Rat) / 274877906944), ((709370204219 : Rat) / 549755813888)⟩
theorem q11EdgeS000G011082P02LogValue_exact : logI q11EdgeS000G011082P02LogArgument = q11EdgeS000G011082P02LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P02LogArgument q11EdgeS000G011082P02LogK q11EdgeS000G011082P02LogPositive q11EdgeS000G011082P02LogValue q11EdgeS000G011082P02LogK_exact q11EdgeS000G011082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P02LogArgument = N3.frac (5679025140696507022014063536020094536590361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (5679025140696507022014063536020094536590361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5679025140696507022014063536020094536590360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P02LogPositive.lo = N3.frac (354685102109) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G011082P02LogPositive.hi = N3.frac (709370204219) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G011082P02LogValue.lo = N3.frac (354685102109) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G011082P02LogValue.hi = N3.frac (709370204219) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (354685102109 : Int) * 274877906944 = (354685102109 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G011082P02LogPositive.lo = q11EdgeS000G011082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (709370204219 : Int) * 549755813888 = (709370204219 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G011082P02LogPositive.hi = q11EdgeS000G011082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P02AtanMagnitude : Rat := ((2382936765366379211269 : Rat) / 25249019025000000000)
def q11EdgeS000G011082P02AtanReduced : Rat := ((25249019025000000000 : Rat) / 2382936765366379211269)
def q11EdgeS000G011082P02AtanRatio : Rat := ((25249019025000000000 : Rat) / 2382936765366379211269)
def q11EdgeS000G011082P02AtanDown : Rat := ((5825079039 : Rat) / 549755813888)
def q11EdgeS000G011082P02AtanUp : Rat := ((11650158079 : Rat) / 1099511627776)
def q11EdgeS000G011082P02AtanIndex : Nat := 0
theorem q11EdgeS000G011082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P02AtanArgument = q11EdgeS000G011082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P02AtanArgument = N3.frac (2382936765366379211269) (25249019025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (0 : Int) * 25249019025000000000 ≤ (2382936765366379211269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382936765366379211269 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P02AtanMagnitude = N3.frac (2382936765366379211269) (25249019025000000000) := rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382936765366379211269 : Int) * 25249019025000000000 = (2382936765366379211269 : Int) * 25249019025000000000 := rfl
  have hBridge11 : q11EdgeS000G011082P02AtanArgument = q11EdgeS000G011082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P02AtanMagnitude = q11EdgeS000G011082P02AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P02AtanMagnitude = N3.frac (2382936765366379211269) (25249019025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (1 : Int) * 25249019025000000000 < (2382936765366379211269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2357687746341379211268 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25249019025000000000 * (2382936765366379211269 : Int) = (25249019025000000000 : Int) * 1 * (2382936765366379211269 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P02AtanMagnitude) = N3.frac (25249019025000000000) (2382936765366379211269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P02AtanReduced = N3.frac (25249019025000000000) (2382936765366379211269) := rfl
  have hInt14 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25249019025000000000 : Int) * 2382936765366379211269 = (25249019025000000000 : Int) * 2382936765366379211269 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P02AtanMagnitude) = q11EdgeS000G011082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P02AtanIndex_exact : atIdx q11EdgeS000G011082P02AtanReduced = q11EdgeS000G011082P02AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P02AtanReduced = N3.frac (25249019025000000000) (2382936765366379211269) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2382936765366379211269 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382936765366379211268 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25249019025000000000 : Int) * 8 < (1 : Int) * 2382936765366379211269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2180944613166379211268 rfl
  have hBridge13 : q11EdgeS000G011082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P02AtanIndex]
theorem q11EdgeS000G011082P02AtanRatio_exact : (q11EdgeS000G011082P02AtanReduced - (q11EdgeS000G011082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P02AtanReduced * ((q11EdgeS000G011082P02AtanIndex : Rat) / 4)) = q11EdgeS000G011082P02AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P02AtanReduced = N3.frac (25249019025000000000) (2382936765366379211269) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25249019025000000000 : Int) * 1 - (0 : Int) * 2382936765366379211269) * (2382936765366379211269 : Int) = (25249019025000000000 : Int) * 2382936765366379211269 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P02AtanReduced - ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (25249019025000000000) (2382936765366379211269) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25249019025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2382936765366379211269 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P02AtanReduced * ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P02AtanReduced * ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25249019025000000000 : Int) * 1 * (2382936765366379211269 : Int) = (25249019025000000000 : Int) * 2382936765366379211269 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P02AtanReduced - ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P02AtanReduced * ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25249019025000000000) (2382936765366379211269) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P02AtanRatio = N3.frac (25249019025000000000) (2382936765366379211269) := rfl
  have hInt35 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2382936765366379211269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25249019025000000000 : Int) * 2382936765366379211269 = (25249019025000000000 : Int) * 2382936765366379211269 := rfl
  have hBridge38 : ((q11EdgeS000G011082P02AtanReduced - ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P02AtanReduced * ((q11EdgeS000G011082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P02AtanDown_exact : rdn q11EdgeS000G011082P02AtanRatio = q11EdgeS000G011082P02AtanDown := by
  have hBridge1 : q11EdgeS000G011082P02AtanRatio = N3.frac (25249019025000000000) (2382936765366379211269) := rfl
  have hInt2 : 0 < (2382936765366379211269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11650158078 : Int) * 2382936765366379211269 ≤ (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1528629040623191019018 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 < ((11650158078 : Int)+1) * 2382936765366379211269 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854307724743188192250 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P02AtanRatio) = N3.frac (11650158078) 1099511627776 := root129_rdn_cert (11650158078 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11650158078 : Int) * 549755813888 = (5825079039 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P02AtanRatio) = q11EdgeS000G011082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P02AtanUp_exact : rup q11EdgeS000G011082P02AtanRatio = q11EdgeS000G011082P02AtanUp := by
  have hBridge1 : q11EdgeS000G011082P02AtanRatio = N3.frac (25249019025000000000) (2382936765366379211269) := rfl
  have hInt2 : 0 < (2382936765366379211269 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11650158079 : Int)-1) * 2382936765366379211269 < (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1528629040623191019017 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 ≤ (11650158079 : Int) * 2382936765366379211269 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 854307724743188192251 rfl
  have hBridge5 : (rup q11EdgeS000G011082P02AtanRatio) = N3.frac (11650158079) 1099511627776 := root129_rup_cert (11650158079 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P02AtanUp = N3.frac (11650158079) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11650158079 : Int) * 1099511627776 = (11650158079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P02AtanRatio) = q11EdgeS000G011082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P02AtanH0 : Rat := ((970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G011082P02AtanH1 : Rat := ((3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G011082P02AtanH2 : Rat := ((2125567420599638324083891459362239703708435466363445025277328783193538013 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G011082P02AtanH3 : Rat := ((1004694644958308258428150154442397837502938594311 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G011082P02AtanH4 : Rat := ((3324240620027934855970295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G011082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P02AtanP1 : Rat := ((33931545810597163521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G011082P02AtanP2 : Rat := ((1151349801096653918838101398290813117441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G011082P02AtanP3 : Rat := ((39067078519933044785896587085021589856556566815374054069761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G011082P02AtanP4 : Rat := ((1325606364485304541449578372306661138142355094711949732328652834311752858388481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G011082P02AtanP5 : Rat := ((44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G011082P02AtanP6 : Rat := ((1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G011082P02AtanH6_exact : hsum (-q11EdgeS000G011082P02AtanDown ^ 2) 6 0 = q11EdgeS000G011082P02AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge8 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (-33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P02AtanH5_exact : hsum (-q11EdgeS000G011082P02AtanDown ^ 2) 5 1 = q11EdgeS000G011082P02AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge8 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (-33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-33931545810597163521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH6)) = q11EdgeS000G011082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P02AtanDown ^ 2) 5 0 q11EdgeS000G011082P02AtanH6 q11EdgeS000G011082P02AtanH5 q11EdgeS000G011082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91b86f40fd7bf21a : q11EdgeS000G011082P02AtanH4 = N3.frac (3324240620027934855970295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanH4_exact : hsum (-q11EdgeS000G011082P02AtanDown ^ 2) 4 2 = q11EdgeS000G011082P02AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge8 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (-33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P02AtanH4 = N3.frac (3324240620027934855970295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91b86f40fd7bf21a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33931545810597163521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-33931545810597163521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH5) = N3.frac (-33931545810597163521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-33931545810597163521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324240620027934855970295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH5)) = N3.frac (3324240620027934855970295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324240620027934855970295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324240620027934855970295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH5)) = q11EdgeS000G011082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P02AtanDown ^ 2) 4 1 q11EdgeS000G011082P02AtanH5 q11EdgeS000G011082P02AtanH4 q11EdgeS000G011082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fed6335894c2d257 : q11EdgeS000G011082P02AtanH3 = N3.frac (1004694644958308258428150154442397837502938594311) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanH3_exact : hsum (-q11EdgeS000G011082P02AtanDown ^ 2) 3 3 = q11EdgeS000G011082P02AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge8 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (-33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P02AtanH3 = N3.frac (1004694644958308258428150154442397837502938594311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fed6335894c2d257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P02AtanH4 = N3.frac (3324240620027934855970295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_91b86f40fd7bf21a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-33931545810597163521 : Int) * (3324240620027934855970295 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-12532958098213976697595435720962644359289855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH4) = N3.frac (-12532958098213976697595435720962644359289855) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-12532958098213976697595435720962644359289855 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004694644958308258428150154442397837502938594311 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH4)) = N3.frac (1004694644958308258428150154442397837502938594311) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004694644958308258428150154442397837502938594311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004694644958308258428150154442397837502938594311 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH4)) = q11EdgeS000G011082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P02AtanDown ^ 2) 3 2 q11EdgeS000G011082P02AtanH4 q11EdgeS000G011082P02AtanH3 q11EdgeS000G011082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bbd7f3969308b1b1 : q11EdgeS000G011082P02AtanH2 = N3.frac (2125567420599638324083891459362239703708435466363445025277328783193538013) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanH2_exact : hsum (-q11EdgeS000G011082P02AtanDown ^ 2) 2 4 = q11EdgeS000G011082P02AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge8 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (-33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P02AtanH2 = N3.frac (2125567420599638324083891459362239703708435466363445025277328783193538013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbd7f3969308b1b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P02AtanH3 = N3.frac (1004694644958308258428150154442397837502938594311) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fed6335894c2d257
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-33931545810597163521 : Int) * (1004694644958308258428150154442397837502938594311 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-34090842371064489202669243816827129301219413006806742545735547329031 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH3) = N3.frac (-34090842371064489202669243816827129301219413006806742545735547329031) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-34090842371064489202669243816827129301219413006806742545735547329031 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125567420599638324083891459362239703708435466363445025277328783193538013 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH3)) = N3.frac (2125567420599638324083891459362239703708435466363445025277328783193538013) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125567420599638324083891459362239703708435466363445025277328783193538013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125567420599638324083891459362239703708435466363445025277328783193538013 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH3)) = q11EdgeS000G011082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P02AtanDown ^ 2) 2 3 q11EdgeS000G011082P02AtanH3 q11EdgeS000G011082P02AtanH2 q11EdgeS000G011082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d163a98ab4e72b7a : q11EdgeS000G011082P02AtanH1 = N3.frac (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanH1_exact : hsum (-q11EdgeS000G011082P02AtanDown ^ 2) 1 5 = q11EdgeS000G011082P02AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge8 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (-33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P02AtanH1 = N3.frac (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d163a98ab4e72b7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P02AtanH2 = N3.frac (2125567420599638324083891459362239703708435466363445025277328783193538013) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bbd7f3969308b1b1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-33931545810597163521 : Int) * (2125567420599638324083891459362239703708435466363445025277328783193538013 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-72123788305589476788092357289354065613838188386252475065109161458347636841732374314290423773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH2) = N3.frac (-72123788305589476788092357289354065613838188386252475065109161458347636841732374314290423773) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-72123788305589476788092357289354065613838188386252475065109161458347636841732374314290423773 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH2)) = N3.frac (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH2)) = q11EdgeS000G011082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P02AtanDown ^ 2) 1 4 q11EdgeS000G011082P02AtanH2 q11EdgeS000G011082P02AtanH1 q11EdgeS000G011082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a6abff9384d642e : q11EdgeS000G011082P02AtanH0 = N3.frac (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanH0_exact : hsum (-q11EdgeS000G011082P02AtanDown ^ 2) 0 6 = q11EdgeS000G011082P02AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge8 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (-33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P02AtanH0 = N3.frac (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8a6abff9384d642e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P02AtanH1 = N3.frac (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d163a98ab4e72b7a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-33931545810597163521 : Int) * (3212107881875514410171523835722184922654882083510276072377972715529510091564266255060027454785641 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-36330595247479746526207608419392832508010241254334293402822956443660983702805909539430005172189937127656890559933987 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH1) = N3.frac (-36330595247479746526207608419392832508010241254334293402822956443660983702805909539430005172189937127656890559933987) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-36330595247479746526207608419392832508010241254334293402822956443660983702805909539430005172189937127656890559933987 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH1)) = N3.frac (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P02AtanDown ^ 2)) * q11EdgeS000G011082P02AtanH1)) = q11EdgeS000G011082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P02AtanDown ^ 2) 0 5 q11EdgeS000G011082P02AtanH1 q11EdgeS000G011082P02AtanH0 q11EdgeS000G011082P02AtanH1_exact hBridge33
theorem q11EdgeS000G011082P02AtanP0_exact : (q11EdgeS000G011082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P02AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d268b653cdddd91c : q11EdgeS000G011082P02AtanP1 = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanP1_exact : (q11EdgeS000G011082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P02AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P02AtanP1 = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d268b653cdddd91c
  have hBridge2 : q11EdgeS000G011082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge10 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (33931545810597163521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02AtanP0 * (q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33931545810597163521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (33931545810597163521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P02AtanP0 * (q11EdgeS000G011082P02AtanDown ^ 2)) = q11EdgeS000G011082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02AtanDown ^ 2) 0 q11EdgeS000G011082P02AtanP0 q11EdgeS000G011082P02AtanP1 q11EdgeS000G011082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_12b3e50d89b9b146 : q11EdgeS000G011082P02AtanP2 = N3.frac (1151349801096653918838101398290813117441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanP2_exact : (q11EdgeS000G011082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P02AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P02AtanP2 = N3.frac (1151349801096653918838101398290813117441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12b3e50d89b9b146
  have hBridge2 : q11EdgeS000G011082P02AtanP1 = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d268b653cdddd91c
  have hBridge3 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge10 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33931545810597163521 : Int) * (33931545810597163521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1151349801096653918838101398290813117441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02AtanP1 * (q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (1151349801096653918838101398290813117441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1151349801096653918838101398290813117441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1151349801096653918838101398290813117441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P02AtanP1 * (q11EdgeS000G011082P02AtanDown ^ 2)) = q11EdgeS000G011082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02AtanDown ^ 2) 1 q11EdgeS000G011082P02AtanP1 q11EdgeS000G011082P02AtanP2 q11EdgeS000G011082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9c14793a4b572062 : q11EdgeS000G011082P02AtanP3 = N3.frac (39067078519933044785896587085021589856556566815374054069761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanP3_exact : (q11EdgeS000G011082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P02AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P02AtanP3 = N3.frac (39067078519933044785896587085021589856556566815374054069761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c14793a4b572062
  have hBridge2 : q11EdgeS000G011082P02AtanP2 = N3.frac (1151349801096653918838101398290813117441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_12b3e50d89b9b146
  have hBridge3 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge10 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1151349801096653918838101398290813117441 : Int) * (33931545810597163521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (39067078519933044785896587085021589856556566815374054069761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02AtanP2 * (q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (39067078519933044785896587085021589856556566815374054069761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39067078519933044785896587085021589856556566815374054069761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (39067078519933044785896587085021589856556566815374054069761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P02AtanP2 * (q11EdgeS000G011082P02AtanDown ^ 2)) = q11EdgeS000G011082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02AtanDown ^ 2) 2 q11EdgeS000G011082P02AtanP2 q11EdgeS000G011082P02AtanP3 q11EdgeS000G011082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_75d63e106cc94b61 : q11EdgeS000G011082P02AtanP4 = N3.frac (1325606364485304541449578372306661138142355094711949732328652834311752858388481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanP4_exact : (q11EdgeS000G011082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P02AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P02AtanP4 = N3.frac (1325606364485304541449578372306661138142355094711949732328652834311752858388481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_75d63e106cc94b61
  have hBridge2 : q11EdgeS000G011082P02AtanP3 = N3.frac (39067078519933044785896587085021589856556566815374054069761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_9c14793a4b572062
  have hBridge3 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge10 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39067078519933044785896587085021589856556566815374054069761 : Int) * (33931545810597163521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1325606364485304541449578372306661138142355094711949732328652834311752858388481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02AtanP3 * (q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (1325606364485304541449578372306661138142355094711949732328652834311752858388481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1325606364485304541449578372306661138142355094711949732328652834311752858388481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1325606364485304541449578372306661138142355094711949732328652834311752858388481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P02AtanP3 * (q11EdgeS000G011082P02AtanDown ^ 2)) = q11EdgeS000G011082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02AtanDown ^ 2) 3 q11EdgeS000G011082P02AtanP3 q11EdgeS000G011082P02AtanP4 q11EdgeS000G011082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4856635bd9d869bb : q11EdgeS000G011082P02AtanP5 = N3.frac (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanP5_exact : (q11EdgeS000G011082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P02AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P02AtanP5 = N3.frac (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4856635bd9d869bb
  have hBridge2 : q11EdgeS000G011082P02AtanP4 = N3.frac (1325606364485304541449578372306661138142355094711949732328652834311752858388481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_75d63e106cc94b61
  have hBridge3 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge10 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1325606364485304541449578372306661138142355094711949732328652834311752858388481 : Int) * (33931545810597163521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02AtanP4 * (q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P02AtanP4 * (q11EdgeS000G011082P02AtanDown ^ 2)) = q11EdgeS000G011082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02AtanDown ^ 2) 4 q11EdgeS000G011082P02AtanP4 q11EdgeS000G011082P02AtanP5 q11EdgeS000G011082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c4d77ceebac4f6ed : q11EdgeS000G011082P02AtanP6 = N3.frac (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanP6_exact : (q11EdgeS000G011082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P02AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P02AtanP6 = N3.frac (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c4d77ceebac4f6ed
  have hBridge2 : q11EdgeS000G011082P02AtanP5 = N3.frac (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4856635bd9d869bb
  have hBridge3 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5825079039 : Int) * (5825079039 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (33931545810597163521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P02AtanDown ^ 2) = (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanDown) := pow_two q11EdgeS000G011082P02AtanDown
  have hBridge10 : (q11EdgeS000G011082P02AtanDown ^ 2) = N3.frac (33931545810597163521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44979873083352271884073466157838028441796154854512367264517398005967967791531421776411689699801601 : Int) * (33931545810597163521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P02AtanP5 * (q11EdgeS000G011082P02AtanDown ^ 2)) = N3.frac (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P02AtanP5 * (q11EdgeS000G011082P02AtanDown ^ 2)) = q11EdgeS000G011082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P02AtanDown ^ 2) 5 q11EdgeS000G011082P02AtanP5 q11EdgeS000G011082P02AtanP6 q11EdgeS000G011082P02AtanP5_exact hBridge19
def q11EdgeS000G011082P02AtanSeries : QI := ⟨((1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Rat) / (385 * 2 ^ 507)), ((1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G011082P02AtanShifted : QI := ⟨((1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Rat) / (385 * 2 ^ 507)), ((1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Rat) / (385 * 2 ^ 507))⟩
def q11EdgeS000G011082P02AtanPositive : QI := ⟨((4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113 : Rat) / (7343292236328125 * 2 ^ 507)), ((4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191 : Rat) / (7343292236328125 * 2 ^ 507))⟩
def q11EdgeS000G011082P02AtanValue : QI := ⟨((857729552029 : Rat) / 549755813888), ((428864776015 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c949dccdc6d879ac : q11EdgeS000G011082P02AtanSeries.lo = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e591b2992726fd1a : q11EdgeS000G011082P02AtanSeries.hi = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanSeries_exact : atser q11EdgeS000G011082P02AtanRatio = q11EdgeS000G011082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P02AtanRatio q11EdgeS000G011082P02AtanDown q11EdgeS000G011082P02AtanUp q11EdgeS000G011082P02AtanH0 q11EdgeS000G011082P02AtanP6 q11EdgeS000G011082P02AtanSeries
    q11EdgeS000G011082P02AtanDown_exact q11EdgeS000G011082P02AtanUp_exact q11EdgeS000G011082P02AtanH0_exact q11EdgeS000G011082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P02AtanDown = N3.frac (5825079039) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082P02AtanUp = N3.frac (11650158079) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P02AtanH0 = N3.frac (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8a6abff9384d642e
  have hBridge7 : q11EdgeS000G011082P02AtanP6 = N3.frac (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c4d77ceebac4f6ed
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5825079039 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5825079039 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (5825079039 : Int) * (970829102083912488044029340459119251324656765383014271604843126524170923465988463555708090515192131452347656790600012253 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (5655156253000189853215613420209410187292631107902137240163224587199172973135002628474170606862760395980802962911690143608093464867 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanH0) = N3.frac (5655156253000189853215613420209410187292631107902137240163224587199172973135002628474170606862760395980802962911690143608093464867) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5825079039 : Int) * (1526236624082613901186601595501808367506378045939741410444698325955229100269955178720350324278461251609534767054597121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8890448967497756840132090181601540608156211454213366747061707887200194684425345153033411516691317435924405984111481458126846719 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanP6) = N3.frac (8890448967497756840132090181601540608156211454213366747061707887200194684425345153033411516691317435924405984111481458126846719) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8890448967497756840132090181601540608156211454213366747061707887200194684425345153033411516691317435924405984111481458126846719 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (683880689807519756933237706277041585242785496477951288235515991323091898801949627156416270514716725840338921854729342932834363 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanP6) / (13 : Rat)) = N3.frac (683880689807519756933237706277041585242785496477951288235515991323091898801949627156416270514716725840338921854729342932834363) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((5655156253000189853215613420209410187292631107902137240163224587199172973135002628474170606862760395980802962911690143608093464867 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (683880689807519756933237706277041585242785496477951288235515991323091898801949627156416270514716725840338921854729342932834363 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanH0) - ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanP6) / (13 : Rat))) = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((5655156253000189853215613420209410187292631107902137240163224587199172973135002628474170606862760395980802962911690143608093464867 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (683880689807519756933237706277041585242785496477951288235515991323091898801949627156416270514716725840338921854729342932834363 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1709166102051762436517538406058517613977781711261047976029230950415105924907776469235242522078076440977698851777552188635676015552933730558694839267209403 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanH0) + ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanP6) / (13 : Rat))) = N3.frac (1709166102051762436517538406058517613977781711261047976029230950415105924907776469235242522078076440977698851777552188635676015552933730558694839267209403) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11650158079 : Int) * 549755813888 - (5825079039 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G011082P02AtanUp - q11EdgeS000G011082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((1709166102051762436517538406058517613977781711261047976029230950415105924907776469235242522078076440977698851777552188635676015552933730558694839267209403 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 507 : Nat) : Int)) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * ((385 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanH0) + ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P02AtanUp - q11EdgeS000G011082P02AtanDown)) = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P02AtanSeries.lo = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c949dccdc6d879ac
  have hBridge52 : q11EdgeS000G011082P02AtanSeries.hi = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e591b2992726fd1a
  have hInt53 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanH0) - ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanP6) / (13 : Rat))) = q11EdgeS000G011082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanH0) + ((q11EdgeS000G011082P02AtanDown * q11EdgeS000G011082P02AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P02AtanUp - q11EdgeS000G011082P02AtanDown)) = q11EdgeS000G011082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_beeddb7d33950607 : q11EdgeS000G011082P02AtanShifted.lo = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93e2aadb6775ff3a : q11EdgeS000G011082P02AtanShifted.hi = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanShifted_exact : atanS q11EdgeS000G011082P02AtanReduced = q11EdgeS000G011082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P02AtanReduced q11EdgeS000G011082P02AtanRatio q11EdgeS000G011082P02AtanIndex q11EdgeS000G011082P02AtanSeries q11EdgeS000G011082P02AtanShifted
    q11EdgeS000G011082P02AtanIndex_exact q11EdgeS000G011082P02AtanRatio_exact q11EdgeS000G011082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P02AtanSeries.lo = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c949dccdc6d879ac
  have hBridge5 : q11EdgeS000G011082P02AtanSeries.hi = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e591b2992726fd1a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P02AtanSeries.lo) = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 507 : Nat) : Int) + (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * 1) * (((385 * 2 ^ 507 : Nat) : Int) : Int) = (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * 1 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P02AtanSeries.hi) = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P02AtanShifted.lo = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beeddb7d33950607
  have hBridge17 : q11EdgeS000G011082P02AtanShifted.hi = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93e2aadb6775ff3a
  have hInt18 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P02AtanSeries.lo) = q11EdgeS000G011082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * ((385 * 2 ^ 507 : Nat) : Int) = (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P02AtanSeries.hi) = q11EdgeS000G011082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b9df965d92a548a9 : q11EdgeS000G011082P02AtanPositive.lo = N3.frac (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_188d802f0a4fc2e2 : q11EdgeS000G011082P02AtanPositive.hi = N3.frac (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P02AtanPositive_exact : atanP q11EdgeS000G011082P02AtanMagnitude = q11EdgeS000G011082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P02AtanMagnitude q11EdgeS000G011082P02AtanReduced q11EdgeS000G011082P02AtanShifted q11EdgeS000G011082P02AtanPositive
    q11EdgeS000G011082P02AtanReduced_exact q11EdgeS000G011082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P02AtanMagnitude = N3.frac (2382936765366379211269) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (1 : Int) * 25249019025000000000 < (2382936765366379211269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2357687746341379211268 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P02AtanShifted.lo = N3.frac (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_beeddb7d33950607
  have hBridge24 : q11EdgeS000G011082P02AtanShifted.hi = N3.frac (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683) (((385 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93e2aadb6775ff3a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (1709166102198475472634684037049962308004926367964320715888363505722817769323763788503505432691640631612396655597929797092919857083054271407880140761706683 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113 : Int) * 100000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P02AtanShifted.hi) = N3.frac (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 507 : Nat) : Int) - (1709166102051762436517537879470386462187568872668014142707210313470273636885284527887929203297314363476485941337023892303797118491963902417100780984749893 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) = (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191 : Int) * 200000000000000000000 * ((385 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P02AtanShifted.lo) = N3.frac (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P02AtanPositive.lo = N3.frac (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9df965d92a548a9
  have hBridge46 : q11EdgeS000G011082P02AtanPositive.hi = N3.frac (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_188d802f0a4fc2e2
  have hInt47 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P02AtanShifted.hi) = q11EdgeS000G011082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) = (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P02AtanShifted.lo) = q11EdgeS000G011082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P02AtanValue_exact : atanI q11EdgeS000G011082P02AtanArgument = q11EdgeS000G011082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P02AtanArgument q11EdgeS000G011082P02AtanMagnitude q11EdgeS000G011082P02AtanPositive q11EdgeS000G011082P02AtanValue
    q11EdgeS000G011082P02AtanMagnitude_exact q11EdgeS000G011082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P02AtanArgument = N3.frac (2382936765366379211269) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (0 : Int) * 25249019025000000000 ≤ (2382936765366379211269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382936765366379211269 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P02AtanPositive.lo = N3.frac (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9df965d92a548a9
  have hBridge10 : q11EdgeS000G011082P02AtanPositive.hi = N3.frac (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191) (((7343292236328125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_188d802f0a4fc2e2
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1715459104058 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) ≤ (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1423311096913125588217080571251746713271622444550039082114503886898558176833691661693795572141761660343906665594647051420947679039639826385159484996188596087190284402688 rfl
  have hInt13 : (4800419111084280167289007107226520837446864465042023042587120976891701898549648472726301124349567031208966887477694482817237686501158972253778384553225826457856772864113 : Int) * 1099511627776 < ((1715459104058 : Int)+1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1653484274278316355032621658432397997674195884860556484172281212508208208947069333496778123037616026431218757718611316104805845789866707612720112469411403912809715597311 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P02AtanPositive.lo) = N3.frac (1715459104058) 1099511627776 := root129_rdn_cert (1715459104058 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1715459104060 : Int)-1) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) < (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1423311113827998066132427121358634631018756228091349889768897640555966338070878276662747608129985190495478666148630089981626483511111029968226558505571001796497785225215 rfl
  have hInt17 : (4800419111087078496392929180654964463900046827342793363561229363740104976563395921718352508261242257009655601791392463490285729133454984569289143750267585011330057570191 : Int) * 1099511627776 ≤ (1715459104060 : Int) * ((7343292236328125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1653484257363443877117275108325510079927062101319245676517887458850800047709882718527826087049392496279646757164628277544127041318395504029653038960028998203502214774784 rfl
  have hBridge18 : (rup q11EdgeS000G011082P02AtanPositive.hi) = N3.frac (1715459104060) 1099511627776 := root129_rup_cert (1715459104060 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P02AtanValue.lo = N3.frac (857729552029) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G011082P02AtanValue.hi = N3.frac (428864776015) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715459104058 : Int) * 549755813888 = (857729552029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P02AtanPositive.lo) = q11EdgeS000G011082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715459104060 : Int) * 274877906944 = (428864776015 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P02AtanPositive.hi) = q11EdgeS000G011082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P02 : EV := ⟨⟨((-709039780231 : Rat) / 1099511627776), ((-177259945057 : Rat) / 274877906944)⟩, ⟨((354685102109 : Rat) / 549755813888), ((709370204219 : Rat) / 1099511627776)⟩, ⟨((857729552029 : Rat) / 549755813888), ((428864776015 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G011082P02AtU_exact : edge q11EdgeS000G011082P02U q11EdgeS000G011082Y = q11EdgeS000G011082P02 := by
  refine q11Edge082_exact q11EdgeS000G011082P02U q11EdgeS000G011082Y q11EdgeS000G011082P02LogArgument q11EdgeS000G011082P02AtanArgument q11EdgeS000G011082P02LogValue q11EdgeS000G011082P02AtanValue q11EdgeS000G011082P02
    q11EdgeS000G011082P02LogArgument_exact q11EdgeS000G011082P02AtanArgument_exact q11EdgeS000G011082P02LogValue_exact q11EdgeS000G011082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P02U = N3.frac (2382936765366379211269) (1250097254127377405000) := rfl
  have hBridge5 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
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
  have hInt17 : 0 < (1250097254127377405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250097254127377404999 rfl
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (2382936765366379211269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2382936765366379211269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P02LogValue.lo = N3.frac (354685102109) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G011082P02LogValue.hi = N3.frac (709370204219) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (354685102109 : Int) * (549755813888 : Int) = (354685102109 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.lo) = N3.frac (354685102109) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (709370204219 : Int) * (1099511627776 : Int) = (709370204219 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.hi) = N3.frac (709370204219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P02AtanValue.lo = N3.frac (857729552029) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G011082P02AtanValue.hi = N3.frac (428864776015) (274877906944) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((354685102109 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-195070711779 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.lo) - (1 : Rat)) = N3.frac (-195070711779) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2382936765366379211269 : Int) * (-195070711779 : Int) * (687248233381950332508716400640000 : Int) = (-464841170944367508458272447837551 : Int) * 1250097254127377405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.lo) - (1 : Rat))) = N3.frac (-464841170944367508458272447837551) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (857729552029 : Int) * (2147650729318594789089738752 : Int) = (67677593054640463599140625 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.lo) = N3.frac (67677593054640463599140625) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-464841170944367508458272447837551 : Int) * 2147650729318594789089738752 + (67677593054640463599140625 : Int) * 687248233381950332508716400640000) * (687248233381950332508716400640000 : Int) = (-443184341166882560106547447837551 : Int) * 687248233381950332508716400640000 * 2147650729318594789089738752 := rfl
  have hBridge57 : ((q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.lo)) = N3.frac (-443184341166882560106547447837551) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((709370204219 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-390141423557 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.hi) - (1 : Rat)) = N3.frac (-390141423557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2382936765366379211269 : Int) * (-390141423557 : Int) * (1374496466763900665017432801280000 : Int) = (-929682341886352080151178516463833 : Int) * 1250097254127377405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.hi) - (1 : Rat))) = N3.frac (-929682341886352080151178516463833) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (428864776015 : Int) * (1073825364659297394544869376 : Int) = (33838796527359683391796875 : Int) * 250019450825475481 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.hi) = N3.frac (33838796527359683391796875) (1073825364659297394544869376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-929682341886352080151178516463833 : Int) * 1073825364659297394544869376 + (33838796527359683391796875 : Int) * 1374496466763900665017432801280000) * (1374496466763900665017432801280000 : Int) = (-886368682331331685409678516463833 : Int) * 1374496466763900665017432801280000 * 1073825364659297394544869376 := rfl
  have hBridge77 : ((q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.hi)) = N3.frac (-886368682331331685409678516463833) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687248233381950332508716400640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-709039780231 : Int) * 687248233381950332508716400640000 ≤ (-443184341166882560106547447837551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47890717961507234446796520423424 rfl
  have hInt80 : (-443184341166882560106547447837551 : Int) * 1099511627776 < ((-709039780231 : Int)+1) * 687248233381950332508716400640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 639357515420443098061919880216575 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.lo))) = N3.frac (-709039780231) 1099511627776 := root129_rdn_cert (-709039780231 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374496466763900665017432801280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-709039780228 : Int)-1) * 1374496466763900665017432801280000 < (-886368682331331685409678516463833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22378364186326811341192630894591 rfl
  have hInt84 : (-886368682331331685409678516463833 : Int) * 1099511627776 ≤ (-709039780228 : Int) * 1374496466763900665017432801280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1352118102577573853676240170385408 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.hi))) = N3.frac (-709039780228) 1099511627776 := root129_rup_cert (-709039780228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P02.g.lo = N3.frac (-709039780231) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-709039780231 : Int) * 1099511627776 = (-709039780231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.lo))) = q11EdgeS000G011082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P02.g.hi = N3.frac (-177259945057) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-709039780228 : Int) * 274877906944 = (-177259945057 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P02AtanValue.hi))) = q11EdgeS000G011082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P02.l.lo = N3.frac (354685102109) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (354685102109 : Int) * 549755813888 = (354685102109 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.lo) = q11EdgeS000G011082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P02.l.hi = N3.frac (709370204219) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (709370204219 : Int) * 1099511627776 = (709370204219 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P02LogValue.hi) = q11EdgeS000G011082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P02.a.lo = N3.frac (857729552029) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (857729552029 : Int) * 549755813888 = (857729552029 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G011082P02AtanValue.lo = q11EdgeS000G011082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P02.a.hi = N3.frac (428864776015) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (428864776015 : Int) * 274877906944 = (428864776015 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G011082P02AtanValue.hi = q11EdgeS000G011082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P02_exact : edge (q11EdgeS000G011082X - pinnedEdge 2) q11EdgeS000G011082Y = q11EdgeS000G011082P02 := by
  rw [q11EdgeS000G011082P02U_exact]
  exact q11EdgeS000G011082P02AtU_exact

end Li2Lean.P0.Q11Data
end
