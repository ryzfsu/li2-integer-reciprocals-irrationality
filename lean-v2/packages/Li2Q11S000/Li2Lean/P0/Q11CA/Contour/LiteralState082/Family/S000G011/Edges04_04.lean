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
def q11EdgeS000G011082P04U : Rat := ((2070412451834534860019 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082P04LogArgument : Rat := ((4287245233673214943600832825724931924680361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082P04AtanArgument : Rat := ((2070412451834534860019 : Rat) / 25249019025000000000)
theorem q11EdgeS000G011082P04U_exact : q11EdgeS000G011082X - pinnedEdge 4 = q11EdgeS000G011082P04U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (24 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (2070412451834534860019 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 4) = N3.frac (2070412451834534860019) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P04U = N3.frac (2070412451834534860019) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2070412451834534860019 : Int) * 1250097254127377405000 = (2070412451834534860019 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 4) = q11EdgeS000G011082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P04LogArgument_exact : q11EdgeS000G011082P04U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P04LogArgument := by
  have hBridge1 : q11EdgeS000G011082P04U = N3.frac (2070412451834534860019) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070412451834534860019 : Int) * (2070412451834534860019 : Int) * (1562743144776808804440516743304534025000000 : Int) = (4286607720711490131650207825724931924680361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082P04U * q11EdgeS000G011082P04U) = N3.frac (4286607720711490131650207825724931924680361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04U ^ 2) = (q11EdgeS000G011082P04U * q11EdgeS000G011082P04U) := pow_two q11EdgeS000G011082P04U
  have hBridge8 : (q11EdgeS000G011082P04U ^ 2) = N3.frac (4286607720711490131650207825724931924680361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4286607720711490131650207825724931924680361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (4287245233673214943600832825724931924680361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P04U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (4287245233673214943600832825724931924680361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P04LogArgument = N3.frac (4287245233673214943600832825724931924680361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4287245233673214943600832825724931924680361 : Int) * 1562743144776808804440516743304534025000000 = (4287245233673214943600832825724931924680361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082P04U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P04AtanArgument_exact : q11EdgeS000G011082P04U / q11EdgeS000G011082Y = q11EdgeS000G011082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P04U = N3.frac (2070412451834534860019) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2070412451834534860019 : Int) * 250019450825475481 * (25249019025000000000 : Int) = (2070412451834534860019 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P04U / q11EdgeS000G011082Y) = N3.frac (2070412451834534860019) (25249019025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P04AtanArgument = N3.frac (2070412451834534860019) (25249019025000000000) := rfl
  have hInt10 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2070412451834534860019 : Int) * 25249019025000000000 = (2070412451834534860019 : Int) * 25249019025000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P04U / q11EdgeS000G011082Y) = q11EdgeS000G011082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P04LogK : Int := 2
def q11EdgeS000G011082P04LogDown : Rat := ((377051404873 : Rat) / 549755813888)
def q11EdgeS000G011082P04LogUp : Rat := ((754102809747 : Rat) / 1099511627776)
def q11EdgeS000G011082P04LogY : Rat := ((-172704409015 : Rat) / 926807218761)
theorem q11EdgeS000G011082P04LogK_exact : logRed q11EdgeS000G011082P04LogArgument = q11EdgeS000G011082P04LogK := by
  have hBridge1 : q11EdgeS000G011082P04LogArgument = N3.frac (4287245233673214943600832825724931924680361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-191710477672731065151280695018081611046759 : Int) * 4287245233673214943600832825724931924680361 + (525940449263667593460617396540678506282228 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P04LogArgument.num = (4287245233673214943600832825724931924680361 : Int) ∧ q11EdgeS000G011082P04LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (-191710477672731065151280695018081611046759) (525940449263667593460617396540678506282228) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4287245233673214943600832825724931924680361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4287245233673214943600832825724931924680361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4287245233673214943600832825724931924680361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562743144776808804440516743304534025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562743144776808804440516743304534025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562743144776808804440516743304534025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125486289553617608881033486609068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4287245233673214943600832825724931924680361 : Int) * 1 * (3125486289553617608881033486609068050000000 : Int) = (4287245233673214943600832825724931924680361 : Int) * 1562743144776808804440516743304534025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P04LogArgument / pow2z (1 : Int)) = N3.frac (4287245233673214943600832825724931924680361) (3125486289553617608881033486609068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125486289553617608881033486609068050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125486289553617608881033486609068049999999 rfl
  have hInt41 : (4 : Int) * 3125486289553617608881033486609068050000000 < (4287245233673214943600832825724931924680361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359790542805174395278364530738523574041082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G011082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4287245233673214943600832825724931924680361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G011082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G011082P04LogDown_exact : rdn (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK) = q11EdgeS000G011082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogArgument = N3.frac (4287245233673214943600832825724931924680361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250972579107235217762066973218136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287245233673214943600832825724931924680361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (4287245233673214943600832825724931924680361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK) = N3.frac (4287245233673214943600832825724931924680361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250972579107235217762066973218136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754102809746 : Int) * 6250972579107235217762066973218136100000000 ≤ (4287245233673214943600832825724931924680361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 967716337580864401647462957057921009307136 rfl
  have hInt18 : (4287245233673214943600832825724931924680361 : Int) * 1099511627776 < ((754102809746 : Int)+1) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5283256241526370816114604016160215090692863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK)) = N3.frac (754102809746) 1099511627776 := root129_rdn_cert (754102809746 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P04LogDown = N3.frac (377051404873) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754102809746 : Int) * 549755813888 = (377051404873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK)) = q11EdgeS000G011082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P04LogUp_exact : rup (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK) = q11EdgeS000G011082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogArgument = N3.frac (4287245233673214943600832825724931924680361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250972579107235217762066973218136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287245233673214943600832825724931924680361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (4287245233673214943600832825724931924680361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK) = N3.frac (4287245233673214943600832825724931924680361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250972579107235217762066973218136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754102809747 : Int)-1) * 6250972579107235217762066973218136100000000 < (4287245233673214943600832825724931924680361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 967716337580864401647462957057921009307135 rfl
  have hInt18 : (4287245233673214943600832825724931924680361 : Int) * 1099511627776 ≤ (754102809747 : Int) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5283256241526370816114604016160215090692864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK)) = N3.frac (754102809747) 1099511627776 := root129_rup_cert (754102809747 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P04LogUp = N3.frac (754102809747) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754102809747 : Int) * 1099511627776 = (754102809747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P04LogArgument / pow2z q11EdgeS000G011082P04LogK)) = q11EdgeS000G011082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P04LogY_exact : logCoordinate q11EdgeS000G011082P04LogDown = q11EdgeS000G011082P04LogY := by
  have hBridge1 : q11EdgeS000G011082P04LogDown = N3.frac (377051404873) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((377051404873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-172704409015 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P04LogDown - (1 : Rat)) = N3.frac (-172704409015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((377051404873 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (926807218761 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P04LogDown + (1 : Rat)) = N3.frac (926807218761) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-172704409015 : Int) * 549755813888 * (926807218761 : Int) = (-172704409015 : Int) * 549755813888 * (926807218761 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P04LogDown - (1 : Rat)) / (q11EdgeS000G011082P04LogDown + (1 : Rat))) = N3.frac (-172704409015) (926807218761) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P04LogDown = ((q11EdgeS000G011082P04LogDown - (1 : Rat)) / (q11EdgeS000G011082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P04LogDown = N3.frac (-172704409015) (926807218761) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt23 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-172704409015 : Int) * 926807218761 = (-172704409015 : Int) * 926807218761 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P04LogDown = q11EdgeS000G011082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P04LogH0 : Rat := ((12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684 : Rat) / 12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759)
def q11EdgeS000G011082P04LogH1 : Rat := ((4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173 : Rat) / 13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279)
def q11EdgeS000G011082P04LogH2 : Rat := ((16681613145239382585662420216132533816400211481002324513694397409476885024 : Rat) / 81334709807864958791863124625336363409517087565687824542253717967663391995)
def q11EdgeS000G011082P04LogH3 : Rat := ((2780526267763894560946602717359658451618854961117 : Rat) / 18937694294739403826641701296000023993461617959119)
def q11EdgeS000G011082P04LogH4 : Rat := ((359893672009684627168828 : Rat) / 3149562609407500404708777)
def q11EdgeS000G011082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P04LogP1 : Rat := ((29826812893220413270225 : Rat) / 858971620747500110375121)
def q11EdgeS000G011082P04LogP2 : Rat := ((889638767367179480189319228031541278871550625 : Rat) / 737832245249587162076949401142858077667335764641)
def q11EdgeS000G011082P04LogP3 : Rat := ((26535089056816104774790162874107025880474579175375365295972892640625 : Rat) / 633776959541804873702829542535088546048185097914450580848730269877896561)
def q11EdgeS000G011082P04LogP4 : Rat := ((791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625 : Rat) / 544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881)
def q11EdgeS000G011082P04LogP5 : Rat := ((23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625 : Rat) / 467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601)
def q11EdgeS000G011082P04LogP6 : Rat := ((704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625 : Rat) / 401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721)
theorem q11EdgeS000G011082P04LogH6_exact : hsum (q11EdgeS000G011082P04LogY ^ 2) 6 0 = q11EdgeS000G011082P04LogH6 := by
  have hBridge1 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt2 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge6 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge8 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P04LogH5_exact : hsum (q11EdgeS000G011082P04LogY ^ 2) 5 1 = q11EdgeS000G011082P04LogH5 := by
  have hBridge1 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt2 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge6 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge8 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29826812893220413270225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 858971620747500110375121 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH6)) = q11EdgeS000G011082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 5 0 q11EdgeS000G011082P04LogH6 q11EdgeS000G011082P04LogH5 q11EdgeS000G011082P04LogH6_exact hBridge32
theorem q11EdgeS000G011082P04LogH4_exact : hsum (q11EdgeS000G011082P04LogY ^ 2) 4 2 = q11EdgeS000G011082P04LogH4 := by
  have hBridge1 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt2 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge6 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge8 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogH4 = N3.frac (359893672009684627168828) (3149562609407500404708777) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9448687828222501214126331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29826812893220413270225 : Int) * (1 : Int) * (9448687828222501214126331 : Int) = (29826812893220413270225 : Int) * 858971620747500110375121 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH5) = N3.frac (29826812893220413270225) (9448687828222501214126331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9448687828222501214126331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3149562609407500404708777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9448687828222501214126331 + (29826812893220413270225 : Int) * 9) * (3149562609407500404708777 : Int) = (359893672009684627168828 : Int) * 9 * 9448687828222501214126331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH5)) = N3.frac (359893672009684627168828) (3149562609407500404708777) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3149562609407500404708777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3149562609407500404708777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359893672009684627168828 : Int) * 3149562609407500404708777 = (359893672009684627168828 : Int) * 3149562609407500404708777 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH5)) = q11EdgeS000G011082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 4 1 q11EdgeS000G011082P04LogH5 q11EdgeS000G011082P04LogH4 q11EdgeS000G011082P04LogH5_exact hBridge32
theorem q11EdgeS000G011082P04LogH3_exact : hsum (q11EdgeS000G011082P04LogY ^ 2) 3 3 = q11EdgeS000G011082P04LogH3 := by
  have hBridge1 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt2 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge6 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge8 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogH3 = N3.frac (2780526267763894560946602717359658451618854961117) (18937694294739403826641701296000023993461617959119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P04LogH4 = N3.frac (359893672009684627168828) (3149562609407500404708777) := rfl
  have hInt19 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3149562609407500404708777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2705384899248486260948814470857146284780231137017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29826812893220413270225 : Int) * (359893672009684627168828 : Int) * (2705384899248486260948814470857146284780231137017 : Int) = (10734481216486899999684035214644595262660546300 : Int) * 858971620747500110375121 * 3149562609407500404708777 := rfl
  have hBridge23 : ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH4) = N3.frac (10734481216486899999684035214644595262660546300) (2705384899248486260948814470857146284780231137017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2705384899248486260948814470857146284780231137017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18937694294739403826641701296000023993461617959119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2705384899248486260948814470857146284780231137017 + (10734481216486899999684035214644595262660546300 : Int) * 7) * (18937694294739403826641701296000023993461617959119 : Int) = (2780526267763894560946602717359658451618854961117 : Int) * 7 * 2705384899248486260948814470857146284780231137017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH4)) = N3.frac (2780526267763894560946602717359658451618854961117) (18937694294739403826641701296000023993461617959119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18937694294739403826641701296000023993461617959119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18937694294739403826641701296000023993461617959119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2780526267763894560946602717359658451618854961117 : Int) * 18937694294739403826641701296000023993461617959119 = (2780526267763894560946602717359658451618854961117 : Int) * 18937694294739403826641701296000023993461617959119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH4)) = q11EdgeS000G011082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 3 2 q11EdgeS000G011082P04LogH4 q11EdgeS000G011082P04LogH3 q11EdgeS000G011082P04LogH4_exact hBridge32
theorem q11EdgeS000G011082P04LogH2_exact : hsum (q11EdgeS000G011082P04LogY ^ 2) 2 4 = q11EdgeS000G011082P04LogH2 := by
  have hBridge1 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt2 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge6 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge8 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogH2 = N3.frac (16681613145239382585662420216132533816400211481002324513694397409476885024) (81334709807864958791863124625336363409517087565687824542253717967663391995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P04LogH3 = N3.frac (2780526267763894560946602717359658451618854961117) (18937694294739403826641701296000023993461617959119) := rfl
  have hInt19 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18937694294739403826641701296000023993461617959119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16266941961572991758372624925067272681903417513137564908450743593532678399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29826812893220413270225 : Int) * (2780526267763894560946602717359658451618854961117 : Int) * (16266941961572991758372624925067272681903417513137564908450743593532678399 : Int) = (82934236733278165457959058213052226899358793572951921048730763188841325 : Int) * 858971620747500110375121 * 18937694294739403826641701296000023993461617959119 := rfl
  have hBridge23 : ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH3) = N3.frac (82934236733278165457959058213052226899358793572951921048730763188841325) (16266941961572991758372624925067272681903417513137564908450743593532678399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16266941961572991758372624925067272681903417513137564908450743593532678399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81334709807864958791863124625336363409517087565687824542253717967663391995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16266941961572991758372624925067272681903417513137564908450743593532678399 + (82934236733278165457959058213052226899358793572951921048730763188841325 : Int) * 5) * (81334709807864958791863124625336363409517087565687824542253717967663391995 : Int) = (16681613145239382585662420216132533816400211481002324513694397409476885024 : Int) * 5 * 16266941961572991758372624925067272681903417513137564908450743593532678399 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH3)) = N3.frac (16681613145239382585662420216132533816400211481002324513694397409476885024) (81334709807864958791863124625336363409517087565687824542253717967663391995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81334709807864958791863124625336363409517087565687824542253717967663391995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81334709807864958791863124625336363409517087565687824542253717967663391995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16681613145239382585662420216132533816400211481002324513694397409476885024 : Int) * 81334709807864958791863124625336363409517087565687824542253717967663391995 = (16681613145239382585662420216132533816400211481002324513694397409476885024 : Int) * 81334709807864958791863124625336363409517087565687824542253717967663391995 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH3)) = q11EdgeS000G011082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 2 3 q11EdgeS000G011082P04LogH3 q11EdgeS000G011082P04LogH2 q11EdgeS000G011082P04LogH3_exact hBridge32
theorem q11EdgeS000G011082P04LogH1_exact : hsum (q11EdgeS000G011082P04LogY ^ 2) 1 5 = q11EdgeS000G011082P04LogH1 := by
  have hBridge1 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt2 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge6 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge8 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogH1 = N3.frac (4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173) (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P04LogH2 = N3.frac (16681613145239382585662420216132533816400211481002324513694397409476885024) (81334709807864958791863124625336363409517087565687824542253717967663391995) := rfl
  have hInt19 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81334709807864958791863124625336363409517087565687824542253717967663391995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29826812893220413270225 : Int) * (16681613145239382585662420216132533816400211481002324513694397409476885024 : Int) * (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) = (99511870808028229396673222490858295293898049145994985543587864104348203909721076613337233522080 : Int) * 858971620747500110375121 * 81334709807864958791863124625336363409517087565687824542253717967663391995 := rfl
  have hBridge23 : ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH2) = N3.frac (99511870808028229396673222490858295293898049145994985543587864104348203909721076613337233522080) (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 + (99511870808028229396673222490858295293898049145994985543587864104348203909721076613337233522080 : Int) * 3) * (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) = (4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173 : Int) * 3 * 13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH2)) = N3.frac (4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173) (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173 : Int) * 13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 = (4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173 : Int) * 13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH2)) = q11EdgeS000G011082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 1 4 q11EdgeS000G011082P04LogH2 q11EdgeS000G011082P04LogH1 q11EdgeS000G011082P04LogH2_exact hBridge32
theorem q11EdgeS000G011082P04LogH0_exact : hsum (q11EdgeS000G011082P04LogY ^ 2) 0 6 = q11EdgeS000G011082P04LogH0 := by
  have hBridge1 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt2 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge6 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge8 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P04LogH0 = N3.frac (12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684) (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P04LogH1 = N3.frac (4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173) (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279) := rfl
  have hInt19 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29826812893220413270225 : Int) * (4757125704587318692955833503663280501435680964624363455017466200733059383609207796412235814759173 : Int) * (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) = (141889898300255280068774461223803965524930317178465557050945624904045921084166731886555022596444047844552425641746523925 : Int) * 858971620747500110375121 * 13972841501337871390677480843517266618425348746435105408421635009886133539098460159396695743711279 := rfl
  have hBridge23 : ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH1) = N3.frac (141889898300255280068774461223803965524930317178465557050945624904045921084166731886555022596444047844552425641746523925) (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 + (141889898300255280068774461223803965524930317178465557050945624904045921084166731886555022596444047844552425641746523925 : Int) * 1) * (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) = (12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684 : Int) * 1 * 12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH1)) = N3.frac (12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684) (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684 : Int) * 12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 = (12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684 : Int) * 12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P04LogY ^ 2) * q11EdgeS000G011082P04LogH1)) = q11EdgeS000G011082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 0 5 q11EdgeS000G011082P04LogH1 q11EdgeS000G011082P04LogH0 q11EdgeS000G011082P04LogH1_exact hBridge32
theorem q11EdgeS000G011082P04LogP0_exact : (q11EdgeS000G011082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P04LogP0 := by
  have hBridge1 : q11EdgeS000G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P04LogP1_exact : (q11EdgeS000G011082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P04LogP1 := by
  have hBridge1 : q11EdgeS000G011082P04LogP1 = N3.frac (29826812893220413270225) (858971620747500110375121) := rfl
  have hBridge2 : q11EdgeS000G011082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt4 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge8 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge10 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29826812893220413270225 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 1 * 858971620747500110375121 := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogP0 * (q11EdgeS000G011082P04LogY ^ 2)) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29826812893220413270225 : Int) * 858971620747500110375121 = (29826812893220413270225 : Int) * 858971620747500110375121 := rfl
  have hBridge19 : (q11EdgeS000G011082P04LogP0 * (q11EdgeS000G011082P04LogY ^ 2)) = q11EdgeS000G011082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 0 q11EdgeS000G011082P04LogP0 q11EdgeS000G011082P04LogP1 q11EdgeS000G011082P04LogP0_exact hBridge19
theorem q11EdgeS000G011082P04LogP2_exact : (q11EdgeS000G011082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P04LogP2 := by
  have hBridge1 : q11EdgeS000G011082P04LogP2 = N3.frac (889638767367179480189319228031541278871550625) (737832245249587162076949401142858077667335764641) := rfl
  have hBridge2 : q11EdgeS000G011082P04LogP1 = N3.frac (29826812893220413270225) (858971620747500110375121) := rfl
  have hBridge3 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt4 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge8 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge10 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge9.trans hBridge8
  have hInt11 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (737832245249587162076949401142858077667335764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29826812893220413270225 : Int) * (29826812893220413270225 : Int) * (737832245249587162076949401142858077667335764641 : Int) = (889638767367179480189319228031541278871550625 : Int) * 858971620747500110375121 * 858971620747500110375121 := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogP1 * (q11EdgeS000G011082P04LogY ^ 2)) = N3.frac (889638767367179480189319228031541278871550625) (737832245249587162076949401142858077667335764641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (737832245249587162076949401142858077667335764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (737832245249587162076949401142858077667335764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (889638767367179480189319228031541278871550625 : Int) * 737832245249587162076949401142858077667335764641 = (889638767367179480189319228031541278871550625 : Int) * 737832245249587162076949401142858077667335764641 := rfl
  have hBridge19 : (q11EdgeS000G011082P04LogP1 * (q11EdgeS000G011082P04LogY ^ 2)) = q11EdgeS000G011082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 1 q11EdgeS000G011082P04LogP1 q11EdgeS000G011082P04LogP2 q11EdgeS000G011082P04LogP1_exact hBridge19
theorem q11EdgeS000G011082P04LogP3_exact : (q11EdgeS000G011082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P04LogP3 := by
  have hBridge1 : q11EdgeS000G011082P04LogP3 = N3.frac (26535089056816104774790162874107025880474579175375365295972892640625) (633776959541804873702829542535088546048185097914450580848730269877896561) := rfl
  have hBridge2 : q11EdgeS000G011082P04LogP2 = N3.frac (889638767367179480189319228031541278871550625) (737832245249587162076949401142858077667335764641) := rfl
  have hBridge3 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt4 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge8 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge10 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge9.trans hBridge8
  have hInt11 : (737832245249587162076949401142858077667335764641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (633776959541804873702829542535088546048185097914450580848730269877896561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (889638767367179480189319228031541278871550625 : Int) * (29826812893220413270225 : Int) * (633776959541804873702829542535088546048185097914450580848730269877896561 : Int) = (26535089056816104774790162874107025880474579175375365295972892640625 : Int) * 737832245249587162076949401142858077667335764641 * 858971620747500110375121 := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogP2 * (q11EdgeS000G011082P04LogY ^ 2)) = N3.frac (26535089056816104774790162874107025880474579175375365295972892640625) (633776959541804873702829542535088546048185097914450580848730269877896561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (633776959541804873702829542535088546048185097914450580848730269877896561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (633776959541804873702829542535088546048185097914450580848730269877896561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26535089056816104774790162874107025880474579175375365295972892640625 : Int) * 633776959541804873702829542535088546048185097914450580848730269877896561 = (26535089056816104774790162874107025880474579175375365295972892640625 : Int) * 633776959541804873702829542535088546048185097914450580848730269877896561 := rfl
  have hBridge19 : (q11EdgeS000G011082P04LogP2 * (q11EdgeS000G011082P04LogY ^ 2)) = q11EdgeS000G011082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 2 q11EdgeS000G011082P04LogP2 q11EdgeS000G011082P04LogP3 q11EdgeS000G011082P04LogP2_exact hBridge19
theorem q11EdgeS000G011082P04LogP4_exact : (q11EdgeS000G011082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P04LogP4 := by
  have hBridge1 : q11EdgeS000G011082P04LogP4 = N3.frac (791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625) (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881) := rfl
  have hBridge2 : q11EdgeS000G011082P04LogP3 = N3.frac (26535089056816104774790162874107025880474579175375365295972892640625) (633776959541804873702829542535088546048185097914450580848730269877896561) := rfl
  have hBridge3 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt4 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge8 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge10 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge9.trans hBridge8
  have hInt11 : (633776959541804873702829542535088546048185097914450580848730269877896561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26535089056816104774790162874107025880474579175375365295972892640625 : Int) * (29826812893220413270225 : Int) * (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 : Int) = (791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625 : Int) * 633776959541804873702829542535088546048185097914450580848730269877896561 * 858971620747500110375121 := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogP3 * (q11EdgeS000G011082P04LogY ^ 2)) = N3.frac (791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625) (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625 : Int) * 544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 = (791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625 : Int) * 544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 := rfl
  have hBridge19 : (q11EdgeS000G011082P04LogP3 * (q11EdgeS000G011082P04LogY ^ 2)) = q11EdgeS000G011082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 3 q11EdgeS000G011082P04LogP3 q11EdgeS000G011082P04LogP4 q11EdgeS000G011082P04LogP3_exact hBridge19
theorem q11EdgeS000G011082P04LogP5_exact : (q11EdgeS000G011082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P04LogP5 := by
  have hBridge1 : q11EdgeS000G011082P04LogP5 = N3.frac (23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625) (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601) := rfl
  have hBridge2 : q11EdgeS000G011082P04LogP4 = N3.frac (791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625) (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881) := rfl
  have hBridge3 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt4 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge8 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge10 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge9.trans hBridge8
  have hInt11 : (544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (791457136402594489181474539862843112330866169657799365695534203248687925867997991937890625 : Int) * (29826812893220413270225 : Int) * (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 : Int) = (23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625 : Int) * 544396422130046937299122630266906491626961639471497613315128636748810397627212733482988145858881 * 858971620747500110375121 := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogP4 * (q11EdgeS000G011082P04LogY ^ 2)) = N3.frac (23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625) (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625 : Int) * 467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 = (23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625 : Int) * 467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 := rfl
  have hBridge19 : (q11EdgeS000G011082P04LogP4 * (q11EdgeS000G011082P04LogY ^ 2)) = q11EdgeS000G011082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 4 q11EdgeS000G011082P04LogP4 q11EdgeS000G011082P04LogP5 q11EdgeS000G011082P04LogP4_exact hBridge19
theorem q11EdgeS000G011082P04LogP6_exact : (q11EdgeS000G011082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P04LogP6 := by
  have hBridge1 : q11EdgeS000G011082P04LogP6 = N3.frac (704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625) (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721) := rfl
  have hBridge2 : q11EdgeS000G011082P04LogP5 = N3.frac (23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625) (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601) := rfl
  have hBridge3 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hInt4 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge8 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge10 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge9.trans hBridge8
  have hInt11 : (467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23606643920484212604246163565867343581325272724361738753395876713350330888029413846712223958050591782744619140625 : Int) * (29826812893220413270225 : Int) * (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 : Int) = (704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625 : Int) * 467621077046186654037896840501128307695913787173908383251751900594500977160961261705846332529451293912301588239639299601 * 858971620747500110375121 := rfl
  have hBridge15 : (q11EdgeS000G011082P04LogP5 * (q11EdgeS000G011082P04LogY ^ 2)) = N3.frac (704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625) (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625 : Int) * 401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 = (704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625 : Int) * 401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 := rfl
  have hBridge19 : (q11EdgeS000G011082P04LogP5 * (q11EdgeS000G011082P04LogY ^ 2)) = q11EdgeS000G011082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04LogY ^ 2) 5 q11EdgeS000G011082P04LogP5 q11EdgeS000G011082P04LogP6 q11EdgeS000G011082P04LogP5_exact hBridge19
def q11EdgeS000G011082P04LogPositive : QI := ⟨((1109628988753 : Rat) / 1099511627776), ((1109628990243 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P04LogPositive_exact : logPos q11EdgeS000G011082P04LogArgument q11EdgeS000G011082P04LogK = q11EdgeS000G011082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P04LogArgument q11EdgeS000G011082P04LogK q11EdgeS000G011082P04LogDown q11EdgeS000G011082P04LogUp q11EdgeS000G011082P04LogY q11EdgeS000G011082P04LogH0 q11EdgeS000G011082P04LogP6 q11EdgeS000G011082P04LogPositive
    q11EdgeS000G011082P04LogDown_exact q11EdgeS000G011082P04LogUp_exact q11EdgeS000G011082P04LogY_exact q11EdgeS000G011082P04LogH0_exact q11EdgeS000G011082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P04LogDown = N3.frac (377051404873) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082P04LogUp = N3.frac (754102809747) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P04LogY = N3.frac (-172704409015) (926807218761) := rfl
  have hBridge7 : q11EdgeS000G011082P04LogH0 = N3.frac (12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684) (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759) := rfl
  have hBridge8 : q11EdgeS000G011082P04LogP6 = N3.frac (704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625) (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (377051404873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 377051404872 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (926807218761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926807218760 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-172704409015 : Int) * 1 < (0 : Int) * 926807218761 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172704409014 rfl
  have hBridge16 : q11EdgeS000G011082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082P04LogY) = N3.frac (172704409015) (926807218761) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-172704409015) (926807218761))
  have hInt18 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-172704409015 : Int) * (12144164209152379400374793367419430529720050854642114060512577740162904334882172449003277557519027258260293190459155213684 : Int) * (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 : Int) = (-2097350702722776538422788758022914505263149776246711978151046686589078622981807242464426276369336272255519712498877237675451260961260 : Int) * 926807218761 * 12002274310852124120306018906195626564195120537463648503461632115258858413798005717116722534922583210415740764817408689759 := rfl
  have hBridge22 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0) = N3.frac (-2097350702722776538422788758022914505263149776246711978151046686589078622981807242464426276369336272255519712498877237675451260961260) (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2097350702722776538422788758022914505263149776246711978151046686589078622981807242464426276369336272255519712498877237675451260961260 : Int) * (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 : Int) = (-4194701405445553076845577516045829010526299552493423956302093373178157245963614484928852552738672544511039424997754475350902521922520 : Int) * 1 * 11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) = N3.frac (-4194701405445553076845577516045829010526299552493423956302093373178157245963614484928852552738672544511039424997754475350902521922520) (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (372273653267682940130530203973980932517433584720995867674598563827516313226607802103497101944048407055611425915662643396434896032330423064148310666164112681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172704409015 : Int) * (704110951253161796892833618157784998891596506909027511246302448951299214567312331633465278624630620278923585260799584308932285400390625 : Int) * (372273653267682940130530203973980932517433584720995867674598563827516313226607802103497101944048407055611425915662643396434896032330423064148310666164112681 : Int) = (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375 : Int) * 926807218761 * 401673234446054571747069275494638210582013298981540460067550179260807857464412866250550619608337346304166035722643983779917890514112189815626721 := rfl
  have hBridge32 : ((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) = N3.frac (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375) (372273653267682940130530203973980932517433584720995867674598563827516313226607802103497101944048407055611425915662643396434896032330423064148310666164112681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (926807218761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-172704409015 : Int) * (-172704409015 : Int) * (858971620747500110375121 : Int) = (29826812893220413270225 : Int) * 926807218761 * 926807218761 := rfl
  have hBridge37 : (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) = N3.frac (29826812893220413270225) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082P04LogY ^ 2) = (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogY) := pow_two q11EdgeS000G011082P04LogY
  have hBridge39 : (q11EdgeS000G011082P04LogY ^ 2) = N3.frac (29826812893220413270225) (858971620747500110375121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 858971620747500110375121 - (29826812893220413270225 : Int) * 1) * (858971620747500110375121 : Int) = (829144807854279697104896 : Int) * 1 * 858971620747500110375121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2)) = N3.frac (829144807854279697104896) (858971620747500110375121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (372273653267682940130530203973980932517433584720995867674598563827516313226607802103497101944048407055611425915662643396434896032330423064148310666164112681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (858971620747500110375121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (359346873927257208523130049206774847179753783633782744688575668244015428975848500522433793692489487077630696644048985414292652705082414677860944735115411456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (829144807854279697104896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375 : Int) * 858971620747500110375121 * (359346873927257208523130049206774847179753783633782744688575668244015428975848500522433793692489487077630696644048985414292652705082414677860944735115411456 : Int) = (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375 : Int) * 372273653267682940130530203973980932517433584720995867674598563827516313226607802103497101944048407055611425915662643396434896032330423064148310666164112681 * (829144807854279697104896 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))) = N3.frac (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375) (359346873927257208523130049206774847179753783633782744688575668244015428975848500522433793692489487077630696644048985414292652705082414677860944735115411456) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (359346873927257208523130049206774847179753783633782744688575668244015428975848500522433793692489487077630696644048985414292652705082414677860944735115411456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375 : Int) * (179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 : Int) = (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375 : Int) * 1 * 359346873927257208523130049206774847179753783633782744688575668244015428975848500522433793692489487077630696644048985414292652705082414677860944735115411456 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2)))) = N3.frac (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375) (179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G011082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G011082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G011082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((754102809747 : Int) * 549755813888 - (377051404873 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G011082P04LogUp - q11EdgeS000G011082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754102809746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (377051404873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (754102809746 : Int) = (1 : Int) * 1099511627776 * (377051404873 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082P04LogUp - q11EdgeS000G011082P04LogDown) / q11EdgeS000G011082P04LogDown) = N3.frac (1) (754102809746) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4194701405445553076845577516045829010526299552493423956302093373178157245963614484928852552738672544511039424997754475350902521922520 : Int) * 179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 - (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375 : Int) * 11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599) * (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) = (-474274758690889201065470813767325059075141939952181048948128293979058777433945881582758335690990787245701909306747834624594439693248433146170044333040116705 : Int) * 11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 * 179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) = N3.frac (-474274758690889201065470813767325059075141939952181048948128293979058777433945881582758335690990787245701909306747834624594439693248433146170044333040116705) (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-474274758690889201065470813767325059075141939952181048948128293979058777433945881582758335690990787245701909306747834624594439693248433146170044333040116705 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096) * (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 : Int) = (605243277000937456634757131545843940486347636273129673914699445611107472840853297797460829004103220033697310185424373745497253548650471752471482630200380243154340634606507 : Int) * 1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) + ((q11EdgeS000G011082P04LogK : Rat) * L2.lo)) = N3.frac (605243277000937456634757131545843940486347636273129673914699445611107472840853297797460829004103220033697310185424373745497253548650471752471482630200380243154340634606507) (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4194701405445553076845577516045829010526299552493423956302093373178157245963614484928852552738672544511039424997754475350902521922520 : Int) * 179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 + (121603065717166781782552293312664431255005604775561960698168930550081337368281355171679310541389143297944372252811356854431817535727775540771484375 : Int) * 11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599) * (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) = (-474274756988446281025135868811592952697839902382102582090260844204693749732807158426819363287480439666253903135526623085235443731202987645981186762239335455 : Int) * 11123794472847455115889985146659452007343449889853835574632975141616819956060013745529326944595333039695007144775993547750611893368599 * 179673436963628604261565024603387423589876891816891372344287834122007714487924250261216896846244743538815348322024492707146326352541207338930472367557705728 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) = N3.frac (-474274756988446281025135868811592952697839902382102582090260844204693749732807158426819363287480439666253903135526623085235443731202987645981186762239335455) (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754102809746 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-474274756988446281025135868811592952697839902382102582090260844204693749732807158426819363287480439666253903135526623085235443731202987645981186762239335455 : Int) * 754102809746 + (1 : Int) * 1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096) * (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) = (-474274756986778452656787753737745957748993539268648443822912933478414418983026496540862781490813364451036033426969183358644634263851858309684223085904616479 : Int) * 1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 * 754102809746 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) + ((q11EdgeS000G011082P04LogUp - q11EdgeS000G011082P04LogDown) / q11EdgeS000G011082P04LogDown)) = N3.frac (-474274756986778452656787753737745957748993539268648443822912933478414418983026496540862781490813364451036033426969183358644634263851858309684223085904616479) (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-474274756986778452656787753737745957748993539268648443822912933478414418983026496540862781490813364451036033426969183358644634263851858309684223085904616479 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096) * (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 : Int) = (605243277813520783170553529778814131386106123511050448877827362417367027543487830115387074790297240447250029509358012163453233995420623717796776083450825193613356773229653 : Int) * 1257714058745400229830955172223711965129138242718239606410014838854054001415469751828518277923713204771707438254171448950024284467788451372513306572903940096 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) + ((q11EdgeS000G011082P04LogUp - q11EdgeS000G011082P04LogDown) / q11EdgeS000G011082P04LogDown)) + ((q11EdgeS000G011082P04LogK : Rat) * L2.hi)) = N3.frac (605243277813520783170553529778814131386106123511050448877827362417367027543487830115387074790297240447250029509358012163453233995420623717796776083450825193613356773229653) (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109628988753 : Int) * 599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 ≤ (605243277000937456634757131545843940486347636273129673914699445611107472840853297797460829004103220033697310185424373745497253548650471752471482630200380243154340634606507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52097174491815142781745444049811620746431931793932007075853098623574236405443844872119166636557332490532208562357014595021196428124903504757320419435751956181348811538432 rfl
  have hInt115 : (605243277000937456634757131545843940486347636273129673914699445611107472840853297797460829004103220033697310185424373745497253548650471752471482630200380243154340634606507 : Int) * 1099511627776 < ((1109628988753 : Int)+1) * 599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 547627623112459716566053462383156502274282943769803767159879379925455114550266447862274085699807988083135049821475654162429042976452566975452653189012248043818651188461567 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) + ((q11EdgeS000G011082P04LogK : Rat) * L2.lo))) = N3.frac (1109628988753) 1099511627776 := root129_rdn_cert (1109628988753 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109628990243 : Int)-1) * 599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 < (605243277813520783170553529778814131386106123511050448877827362417367027543487830115387074790297240447250029509358012163453233995420623717796776083450825193613356773229653 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 506689604736982527560158432839192791139575690827526358228542756165480927864382812451414690451718113349509487364502722493892232137970272600379503115836264909170670701641727 rfl
  have hInt119 : (605243277813520783170553529778814131386106123511050448877827362417367027543487830115387074790297240447250029509358012163453233995420623717796776083450825193613356773229653 : Int) * 1099511627776 ≤ (1109628990243 : Int) * 599724797604274859347798906432968123020714875563735774235732478549029350955710292734393252336365320573667258383832668757450239404577470480209973608448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93035192867292331787640473593775331881139184736209416007189722383548423091327480282978561884647207224157771019329946263558007266607197879830470492611735090829329298358272 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) + ((q11EdgeS000G011082P04LogUp - q11EdgeS000G011082P04LogDown) / q11EdgeS000G011082P04LogDown)) + ((q11EdgeS000G011082P04LogK : Rat) * L2.hi))) = N3.frac (1109628990243) 1099511627776 := root129_rup_cert (1109628990243 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082P04LogPositive.lo = N3.frac (1109628988753) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G011082P04LogPositive.hi = N3.frac (1109628990243) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109628988753 : Int) * 1099511627776 = (1109628988753 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) + ((q11EdgeS000G011082P04LogK : Rat) * L2.lo))) = q11EdgeS000G011082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109628990243 : Int) * 1099511627776 = (1109628990243 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082P04LogY * q11EdgeS000G011082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P04LogY) * q11EdgeS000G011082P04LogP6) / ((1 : Rat) - (q11EdgeS000G011082P04LogY ^ 2))))) + ((q11EdgeS000G011082P04LogUp - q11EdgeS000G011082P04LogDown) / q11EdgeS000G011082P04LogDown)) + ((q11EdgeS000G011082P04LogK : Rat) * L2.hi))) = q11EdgeS000G011082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082P04LogValue : QI := ⟨((1109628988753 : Rat) / 1099511627776), ((1109628990243 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P04LogValue_exact : logI q11EdgeS000G011082P04LogArgument = q11EdgeS000G011082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P04LogArgument q11EdgeS000G011082P04LogK q11EdgeS000G011082P04LogPositive q11EdgeS000G011082P04LogValue q11EdgeS000G011082P04LogK_exact q11EdgeS000G011082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P04LogArgument = N3.frac (4287245233673214943600832825724931924680361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (4287245233673214943600832825724931924680361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287245233673214943600832825724931924680360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P04LogPositive.lo = N3.frac (1109628988753) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082P04LogPositive.hi = N3.frac (1109628990243) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082P04LogValue.lo = N3.frac (1109628988753) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082P04LogValue.hi = N3.frac (1109628990243) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1109628988753 : Int) * 1099511627776 = (1109628988753 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082P04LogPositive.lo = q11EdgeS000G011082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109628990243 : Int) * 1099511627776 = (1109628990243 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082P04LogPositive.hi = q11EdgeS000G011082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P04AtanMagnitude : Rat := ((2070412451834534860019 : Rat) / 25249019025000000000)
def q11EdgeS000G011082P04AtanReduced : Rat := ((25249019025000000000 : Rat) / 2070412451834534860019)
def q11EdgeS000G011082P04AtanRatio : Rat := ((25249019025000000000 : Rat) / 2070412451834534860019)
def q11EdgeS000G011082P04AtanDown : Rat := ((6704362211 : Rat) / 549755813888)
def q11EdgeS000G011082P04AtanUp : Rat := ((13408724423 : Rat) / 1099511627776)
def q11EdgeS000G011082P04AtanIndex : Nat := 0
theorem q11EdgeS000G011082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P04AtanArgument = q11EdgeS000G011082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P04AtanArgument = N3.frac (2070412451834534860019) (25249019025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (0 : Int) * 25249019025000000000 ≤ (2070412451834534860019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070412451834534860019 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P04AtanMagnitude = N3.frac (2070412451834534860019) (25249019025000000000) := rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070412451834534860019 : Int) * 25249019025000000000 = (2070412451834534860019 : Int) * 25249019025000000000 := rfl
  have hBridge11 : q11EdgeS000G011082P04AtanArgument = q11EdgeS000G011082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P04AtanMagnitude = q11EdgeS000G011082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P04AtanMagnitude = N3.frac (2070412451834534860019) (25249019025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (1 : Int) * 25249019025000000000 < (2070412451834534860019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2045163432809534860018 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25249019025000000000 * (2070412451834534860019 : Int) = (25249019025000000000 : Int) * 1 * (2070412451834534860019 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P04AtanMagnitude) = N3.frac (25249019025000000000) (2070412451834534860019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P04AtanReduced = N3.frac (25249019025000000000) (2070412451834534860019) := rfl
  have hInt14 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25249019025000000000 : Int) * 2070412451834534860019 = (25249019025000000000 : Int) * 2070412451834534860019 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P04AtanMagnitude) = q11EdgeS000G011082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P04AtanIndex_exact : atIdx q11EdgeS000G011082P04AtanReduced = q11EdgeS000G011082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P04AtanReduced = N3.frac (25249019025000000000) (2070412451834534860019) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2070412451834534860019 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070412451834534860018 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25249019025000000000 : Int) * 8 < (1 : Int) * 2070412451834534860019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1868420299634534860018 rfl
  have hBridge13 : q11EdgeS000G011082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P04AtanIndex]
theorem q11EdgeS000G011082P04AtanRatio_exact : (q11EdgeS000G011082P04AtanReduced - (q11EdgeS000G011082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P04AtanReduced * ((q11EdgeS000G011082P04AtanIndex : Rat) / 4)) = q11EdgeS000G011082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P04AtanReduced = N3.frac (25249019025000000000) (2070412451834534860019) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25249019025000000000 : Int) * 1 - (0 : Int) * 2070412451834534860019) * (2070412451834534860019 : Int) = (25249019025000000000 : Int) * 2070412451834534860019 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P04AtanReduced - ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (25249019025000000000) (2070412451834534860019) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25249019025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2070412451834534860019 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P04AtanReduced * ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P04AtanReduced * ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25249019025000000000 : Int) * 1 * (2070412451834534860019 : Int) = (25249019025000000000 : Int) * 2070412451834534860019 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P04AtanReduced - ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P04AtanReduced * ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25249019025000000000) (2070412451834534860019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P04AtanRatio = N3.frac (25249019025000000000) (2070412451834534860019) := rfl
  have hInt35 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2070412451834534860019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25249019025000000000 : Int) * 2070412451834534860019 = (25249019025000000000 : Int) * 2070412451834534860019 := rfl
  have hBridge38 : ((q11EdgeS000G011082P04AtanReduced - ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P04AtanReduced * ((q11EdgeS000G011082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P04AtanDown_exact : rdn q11EdgeS000G011082P04AtanRatio = q11EdgeS000G011082P04AtanDown := by
  have hBridge1 : q11EdgeS000G011082P04AtanRatio = N3.frac (25249019025000000000) (2070412451834534860019) := rfl
  have hInt2 : 0 < (2070412451834534860019 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13408724422 : Int) * 2070412451834534860019 ≤ (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1398316157852883315982 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 < ((13408724422 : Int)+1) * 2070412451834534860019 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 672096293981651544036 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P04AtanRatio) = N3.frac (13408724422) 1099511627776 := root129_rdn_cert (13408724422 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13408724422 : Int) * 549755813888 = (6704362211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P04AtanRatio) = q11EdgeS000G011082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P04AtanUp_exact : rup q11EdgeS000G011082P04AtanRatio = q11EdgeS000G011082P04AtanUp := by
  have hBridge1 : q11EdgeS000G011082P04AtanRatio = N3.frac (25249019025000000000) (2070412451834534860019) := rfl
  have hInt2 : 0 < (2070412451834534860019 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13408724423 : Int)-1) * 2070412451834534860019 < (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1398316157852883315981 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 ≤ (13408724423 : Int) * 2070412451834534860019 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 672096293981651544037 rfl
  have hBridge5 : (rup q11EdgeS000G011082P04AtanRatio) = N3.frac (13408724423) 1099511627776 := root129_rup_cert (13408724423 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P04AtanUp = N3.frac (13408724423) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13408724423 : Int) * 1099511627776 = (13408724423 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P04AtanRatio) = q11EdgeS000G011082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P04AtanH0 : Rat := ((8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G011082P04AtanH1 : Rat := ((9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G011082P04AtanH2 : Rat := ((19129608753871518804964416542039145351928041491247409956913581278559517117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G011082P04AtanH3 : Rat := ((9041995475411900358190023642502674460973562258799 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G011082P04AtanH4 : Rat := ((3324141467686323667165295 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G011082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P04AtanP1 : Rat := ((44948472656284808521 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G011082P04AtanP2 : Rat := ((2020365194132783110372809719445634207441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G011082P04AtanP3 : Rat := ((90812329684186950492591703475672180346549756251824278404761 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G011082P04AtanP4 : Rat := ((4081875517663198385114201596706006424050569075993934731524323684999568219768481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G011082P04AtanP5 : Rat := ((183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G011082P04AtanP6 : Rat := ((8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G011082P04AtanH6_exact : hsum (-q11EdgeS000G011082P04AtanDown ^ 2) 6 0 = q11EdgeS000G011082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge8 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (-44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P04AtanH5_exact : hsum (-q11EdgeS000G011082P04AtanDown ^ 2) 5 1 = q11EdgeS000G011082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge8 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (-44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-44948472656284808521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH6)) = q11EdgeS000G011082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P04AtanDown ^ 2) 5 0 q11EdgeS000G011082P04AtanH6 q11EdgeS000G011082P04AtanH5 q11EdgeS000G011082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_708c0cb118cf3ed6 : q11EdgeS000G011082P04AtanH4 = N3.frac (3324141467686323667165295) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanH4_exact : hsum (-q11EdgeS000G011082P04AtanDown ^ 2) 4 2 = q11EdgeS000G011082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge8 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (-44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P04AtanH4 = N3.frac (3324141467686323667165295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_708c0cb118cf3ed6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-44948472656284808521 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-44948472656284808521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH5) = N3.frac (-44948472656284808521) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-44948472656284808521 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324141467686323667165295 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH5)) = N3.frac (3324141467686323667165295) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324141467686323667165295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324141467686323667165295 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH5)) = q11EdgeS000G011082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P04AtanDown ^ 2) 4 1 q11EdgeS000G011082P04AtanH5 q11EdgeS000G011082P04AtanH4 q11EdgeS000G011082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9003391219e7924a : q11EdgeS000G011082P04AtanH3 = N3.frac (9041995475411900358190023642502674460973562258799) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanH3_exact : hsum (-q11EdgeS000G011082P04AtanDown ^ 2) 3 3 = q11EdgeS000G011082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge8 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (-44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P04AtanH3 = N3.frac (9041995475411900358190023642502674460973562258799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9003391219e7924a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P04AtanH4 = N3.frac (3324141467686323667165295) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_708c0cb118cf3ed6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-44948472656284808521 : Int) * (3324141467686323667165295 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-149415081865921170753751418475246163931478695 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH4) = N3.frac (-149415081865921170753751418475246163931478695) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-149415081865921170753751418475246163931478695 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041995475411900358190023642502674460973562258799 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH4)) = N3.frac (9041995475411900358190023642502674460973562258799) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041995475411900358190023642502674460973562258799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041995475411900358190023642502674460973562258799 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH4)) = q11EdgeS000G011082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P04AtanDown ^ 2) 3 2 q11EdgeS000G011082P04AtanH4 q11EdgeS000G011082P04AtanH3 q11EdgeS000G011082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4dbe5ab923bd8603 : q11EdgeS000G011082P04AtanH2 = N3.frac (19129608753871518804964416542039145351928041491247409956913581278559517117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanH2_exact : hsum (-q11EdgeS000G011082P04AtanDown ^ 2) 2 4 = q11EdgeS000G011082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge8 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (-44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P04AtanH2 = N3.frac (19129608753871518804964416542039145351928041491247409956913581278559517117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4dbe5ab923bd8603
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P04AtanH3 = N3.frac (9041995475411900358190023642502674460973562258799) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9003391219e7924a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-44948472656284808521 : Int) * (9041995475411900358190023642502674460973562258799 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-406423886384802760945341638553840453286515921780314799387173962426279 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH3) = N3.frac (-406423886384802760945341638553840453286515921780314799387173962426279) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-406423886384802760945341638553840453286515921780314799387173962426279 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19129608753871518804964416542039145351928041491247409956913581278559517117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH3)) = N3.frac (19129608753871518804964416542039145351928041491247409956913581278559517117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19129608753871518804964416542039145351928041491247409956913581278559517117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19129608753871518804964416542039145351928041491247409956913581278559517117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH3)) = q11EdgeS000G011082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P04AtanDown ^ 2) 2 3 q11EdgeS000G011082P04AtanH3 q11EdgeS000G011082P04AtanH2 q11EdgeS000G011082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ab1526af7a55afce : q11EdgeS000G011082P04AtanH1 = N3.frac (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanH1_exact : hsum (-q11EdgeS000G011082P04AtanDown ^ 2) 1 5 = q11EdgeS000G011082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge8 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (-44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P04AtanH1 = N3.frac (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab1526af7a55afce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P04AtanH2 = N3.frac (19129608753871518804964416542039145351928041491247409956913581278559517117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4dbe5ab923bd8603
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44948472656284808521 : Int) * (19129608753871518804964416542039145351928041491247409956913581278559517117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-859846695998820472718631674287706202265713173160754319774701055529275205010798277832566953957 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH2) = N3.frac (-859846695998820472718631674287706202265713173160754319774701055529275205010798277832566953957) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-859846695998820472718631674287706202265713173160754319774701055529275205010798277832566953957 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH2)) = N3.frac (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH2)) = q11EdgeS000G011082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P04AtanDown ^ 2) 1 4 q11EdgeS000G011082P04AtanH2 q11EdgeS000G011082P04AtanH1 q11EdgeS000G011082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_877f55cc13142162 : q11EdgeS000G011082P04AtanH0 = N3.frac (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanH0_exact : hsum (-q11EdgeS000G011082P04AtanDown ^ 2) 0 6 = q11EdgeS000G011082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge8 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (-44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P04AtanH0 = N3.frac (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_877f55cc13142162
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P04AtanH1 = N3.frac (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ab1526af7a55afce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-44948472656284808521 : Int) * (9636112913025294715332945706707871248352905081053143735089729427986126128219363558271078411216923 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-433128557783990412815431949857354438875859907663182509441706541889864233062310117459768043900808270309331209649800883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH1) = N3.frac (-433128557783990412815431949857354438875859907663182509441706541889864233062310117459768043900808270309331209649800883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-433128557783990412815431949857354438875859907663182509441706541889864233062310117459768043900808270309331209649800883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH1)) = N3.frac (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P04AtanDown ^ 2)) * q11EdgeS000G011082P04AtanH1)) = q11EdgeS000G011082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P04AtanDown ^ 2) 0 5 q11EdgeS000G011082P04AtanH1 q11EdgeS000G011082P04AtanH0 q11EdgeS000G011082P04AtanH1_exact hBridge33
theorem q11EdgeS000G011082P04AtanP0_exact : (q11EdgeS000G011082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0d7e778264919690 : q11EdgeS000G011082P04AtanP1 = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanP1_exact : (q11EdgeS000G011082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P04AtanP1 = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d7e778264919690
  have hBridge2 : q11EdgeS000G011082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge10 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (44948472656284808521 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04AtanP0 * (q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44948472656284808521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (44948472656284808521 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P04AtanP0 * (q11EdgeS000G011082P04AtanDown ^ 2)) = q11EdgeS000G011082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04AtanDown ^ 2) 0 q11EdgeS000G011082P04AtanP0 q11EdgeS000G011082P04AtanP1 q11EdgeS000G011082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_53fa71701ed502e7 : q11EdgeS000G011082P04AtanP2 = N3.frac (2020365194132783110372809719445634207441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanP2_exact : (q11EdgeS000G011082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P04AtanP2 = N3.frac (2020365194132783110372809719445634207441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53fa71701ed502e7
  have hBridge2 : q11EdgeS000G011082P04AtanP1 = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0d7e778264919690
  have hBridge3 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge10 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44948472656284808521 : Int) * (44948472656284808521 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2020365194132783110372809719445634207441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04AtanP1 * (q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (2020365194132783110372809719445634207441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2020365194132783110372809719445634207441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2020365194132783110372809719445634207441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P04AtanP1 * (q11EdgeS000G011082P04AtanDown ^ 2)) = q11EdgeS000G011082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04AtanDown ^ 2) 1 q11EdgeS000G011082P04AtanP1 q11EdgeS000G011082P04AtanP2 q11EdgeS000G011082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e1b96bcd33eacefd : q11EdgeS000G011082P04AtanP3 = N3.frac (90812329684186950492591703475672180346549756251824278404761) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanP3_exact : (q11EdgeS000G011082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P04AtanP3 = N3.frac (90812329684186950492591703475672180346549756251824278404761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e1b96bcd33eacefd
  have hBridge2 : q11EdgeS000G011082P04AtanP2 = N3.frac (2020365194132783110372809719445634207441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_53fa71701ed502e7
  have hBridge3 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge10 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2020365194132783110372809719445634207441 : Int) * (44948472656284808521 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (90812329684186950492591703475672180346549756251824278404761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04AtanP2 * (q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (90812329684186950492591703475672180346549756251824278404761) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90812329684186950492591703475672180346549756251824278404761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (90812329684186950492591703475672180346549756251824278404761 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P04AtanP2 * (q11EdgeS000G011082P04AtanDown ^ 2)) = q11EdgeS000G011082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04AtanDown ^ 2) 2 q11EdgeS000G011082P04AtanP2 q11EdgeS000G011082P04AtanP3 q11EdgeS000G011082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c40eaf144f6763aa : q11EdgeS000G011082P04AtanP4 = N3.frac (4081875517663198385114201596706006424050569075993934731524323684999568219768481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanP4_exact : (q11EdgeS000G011082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P04AtanP4 = N3.frac (4081875517663198385114201596706006424050569075993934731524323684999568219768481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c40eaf144f6763aa
  have hBridge2 : q11EdgeS000G011082P04AtanP3 = N3.frac (90812329684186950492591703475672180346549756251824278404761) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e1b96bcd33eacefd
  have hBridge3 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge10 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90812329684186950492591703475672180346549756251824278404761 : Int) * (44948472656284808521 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4081875517663198385114201596706006424050569075993934731524323684999568219768481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04AtanP3 * (q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (4081875517663198385114201596706006424050569075993934731524323684999568219768481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4081875517663198385114201596706006424050569075993934731524323684999568219768481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4081875517663198385114201596706006424050569075993934731524323684999568219768481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P04AtanP3 * (q11EdgeS000G011082P04AtanDown ^ 2)) = q11EdgeS000G011082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04AtanDown ^ 2) 3 q11EdgeS000G011082P04AtanP3 q11EdgeS000G011082P04AtanP4 q11EdgeS000G011082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0b3185442af61abf : q11EdgeS000G011082P04AtanP5 = N3.frac (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanP5_exact : (q11EdgeS000G011082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P04AtanP5 = N3.frac (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b3185442af61abf
  have hBridge2 : q11EdgeS000G011082P04AtanP4 = N3.frac (4081875517663198385114201596706006424050569075993934731524323684999568219768481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c40eaf144f6763aa
  have hBridge3 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge10 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4081875517663198385114201596706006424050569075993934731524323684999568219768481 : Int) * (44948472656284808521 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04AtanP4 * (q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P04AtanP4 * (q11EdgeS000G011082P04AtanDown ^ 2)) = q11EdgeS000G011082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04AtanDown ^ 2) 4 q11EdgeS000G011082P04AtanP4 q11EdgeS000G011082P04AtanP5 q11EdgeS000G011082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ae82635e7ce32c8f : q11EdgeS000G011082P04AtanP6 = N3.frac (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanP6_exact : (q11EdgeS000G011082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P04AtanP6 = N3.frac (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ae82635e7ce32c8f
  have hBridge2 : q11EdgeS000G011082P04AtanP5 = N3.frac (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0b3185442af61abf
  have hBridge3 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6704362211 : Int) * (6704362211 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (44948472656284808521 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P04AtanDown ^ 2) = (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanDown) := pow_two q11EdgeS000G011082P04AtanDown
  have hBridge10 : (q11EdgeS000G011082P04AtanDown ^ 2) = N3.frac (44948472656284808521) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183474070092042670559900812815005433595251021035002902709511933509952224202320163789466400036026601 : Int) * (44948472656284808521 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P04AtanP5 * (q11EdgeS000G011082P04AtanDown ^ 2)) = N3.frac (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P04AtanP5 * (q11EdgeS000G011082P04AtanDown ^ 2)) = q11EdgeS000G011082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P04AtanDown ^ 2) 5 q11EdgeS000G011082P04AtanP5 q11EdgeS000G011082P04AtanP6 q11EdgeS000G011082P04AtanP5_exact hBridge19
def q11EdgeS000G011082P04AtanSeries : QI := ⟨((230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Rat) / (45045 * 2 ^ 507)), ((230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G011082P04AtanShifted : QI := ⟨((230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Rat) / (45045 * 2 ^ 507)), ((230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G011082P04AtanPositive : QI := ⟨((561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721 : Rat) / (859165191650390625 * 2 ^ 507)), ((561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G011082P04AtanValue : QI := ⟨((428425191605 : Rat) / 274877906944), ((856850383211 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ce98c4ab0e30994d : q11EdgeS000G011082P04AtanSeries.lo = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_10f650a10b145a87 : q11EdgeS000G011082P04AtanSeries.hi = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanSeries_exact : atser q11EdgeS000G011082P04AtanRatio = q11EdgeS000G011082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P04AtanRatio q11EdgeS000G011082P04AtanDown q11EdgeS000G011082P04AtanUp q11EdgeS000G011082P04AtanH0 q11EdgeS000G011082P04AtanP6 q11EdgeS000G011082P04AtanSeries
    q11EdgeS000G011082P04AtanDown_exact q11EdgeS000G011082P04AtanUp_exact q11EdgeS000G011082P04AtanH0_exact q11EdgeS000G011082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P04AtanDown = N3.frac (6704362211) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082P04AtanUp = N3.frac (13408724423) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P04AtanH0 = N3.frac (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_877f55cc13142162
  have hBridge7 : q11EdgeS000G011082P04AtanP6 = N3.frac (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_ae82635e7ce32c8f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (6704362211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6704362211 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6704362211 : Int) * (8737355765554655719702184500657990442975607120710754270574771838783641395814159115069767916639378084234968491920789715277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (58578397818647609262286333940361335761084810774875696392948369565888029579071741949814952648857244542486497602009401372380568197447 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanH0) = N3.frac (58578397818647609262286333940361335761084810774875696392948369565888029579071741949814952648857244542486497602009401372380568197447) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6704362211 : Int) * (8246879222669462359391682901758501710852103834597135947243844520429180639839189125603995033467454770710577338947467121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (55290065419146197985992499794244524318215693558521232653531320805124816183430660690581556853010884063103664329232337080197364531 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanP6) = N3.frac (55290065419146197985992499794244524318215693558521232653531320805124816183430660690581556853010884063103664329232337080197364531) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (55290065419146197985992499794244524318215693558521232653531320805124816183430660690581556853010884063103664329232337080197364531 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (55290065419146197985992499794244524318215693558521232653531320805124816183430660690581556853010884063103664329232337080197364531 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanP6) / (13 : Rat)) = N3.frac (55290065419146197985992499794244524318215693558521232653531320805124816183430660690581556853010884063103664329232337080197364531) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((58578397818647609262286333940361335761084810774875696392948369565888029579071741949814952648857244542486497602009401372380568197447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (55290065419146197985992499794244524318215693558521232653531320805124816183430660690581556853010884063103664329232337080197364531 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanH0) - ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanP6) / (13 : Rat))) = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((58578397818647609262286333940361335761084810774875696392948369565888029579071741949814952648857244542486497602009401372380568197447 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (55290065419146197985992499794244524318215693558521232653531320805124816183430660690581556853010884063103664329232337080197364531 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (230155047182516192121732722553781910485896705301443503190674160320786307952366039474953037234758518636566277288612105092339844532591107110616883483947681099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanH0) + ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanP6) / (13 : Rat))) = N3.frac (230155047182516192121732722553781910485896705301443503190674160320786307952366039474953037234758518636566277288612105092339844532591107110616883483947681099) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13408724423 : Int) * 549755813888 - (6704362211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G011082P04AtanUp - q11EdgeS000G011082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((230155047182516192121732722553781910485896705301443503190674160320786307952366039474953037234758518636566277288612105092339844532591107110616883483947681099 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanH0) + ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P04AtanUp - q11EdgeS000G011082P04AtanDown)) = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P04AtanSeries.lo = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce98c4ab0e30994d
  have hBridge52 : q11EdgeS000G011082P04AtanSeries.hi = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10f650a10b145a87
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanH0) - ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanP6) / (13 : Rat))) = q11EdgeS000G011082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanH0) + ((q11EdgeS000G011082P04AtanDown * q11EdgeS000G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P04AtanUp - q11EdgeS000G011082P04AtanDown)) = q11EdgeS000G011082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b499bf713a69c690 : q11EdgeS000G011082P04AtanShifted.lo = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f79a862e57ed680b : q11EdgeS000G011082P04AtanShifted.hi = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanShifted_exact : atanS q11EdgeS000G011082P04AtanReduced = q11EdgeS000G011082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P04AtanReduced q11EdgeS000G011082P04AtanRatio q11EdgeS000G011082P04AtanIndex q11EdgeS000G011082P04AtanSeries q11EdgeS000G011082P04AtanShifted
    q11EdgeS000G011082P04AtanIndex_exact q11EdgeS000G011082P04AtanRatio_exact q11EdgeS000G011082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P04AtanSeries.lo = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce98c4ab0e30994d
  have hBridge5 : q11EdgeS000G011082P04AtanSeries.hi = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10f650a10b145a87
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P04AtanSeries.lo) = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P04AtanSeries.hi) = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P04AtanShifted.lo = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b499bf713a69c690
  have hBridge17 : q11EdgeS000G011082P04AtanShifted.hi = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f79a862e57ed680b
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P04AtanSeries.lo) = q11EdgeS000G011082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P04AtanSeries.hi) = q11EdgeS000G011082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d0d7ed8b48bad08c : q11EdgeS000G011082P04AtanPositive.lo = N3.frac (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ed8273e7b00b297c : q11EdgeS000G011082P04AtanPositive.hi = N3.frac (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P04AtanPositive_exact : atanP q11EdgeS000G011082P04AtanMagnitude = q11EdgeS000G011082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P04AtanMagnitude q11EdgeS000G011082P04AtanReduced q11EdgeS000G011082P04AtanShifted q11EdgeS000G011082P04AtanPositive
    q11EdgeS000G011082P04AtanReduced_exact q11EdgeS000G011082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P04AtanMagnitude = N3.frac (2070412451834534860019) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (1 : Int) * 25249019025000000000 < (2070412451834534860019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2045163432809534860018 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P04AtanShifted.lo = N3.frac (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b499bf713a69c690
  have hBridge24 : q11EdgeS000G011082P04AtanShifted.hi = N3.frac (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f79a862e57ed680b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (230155047199681617347438761379780939687072630135726413754192669291788593749036555829339797776545528940825920335596285281837373991615210389971563758803862859 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P04AtanShifted.hi) = N3.frac (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (230155047182516192121732339393628555802744662373419929076120635086029947400223750502899857719782367462087691558423113726913287224197305530520917716211481269 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P04AtanShifted.lo) = N3.frac (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P04AtanPositive.lo = N3.frac (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0d7ed8b48bad08c
  have hBridge46 : q11EdgeS000G011082P04AtanPositive.hi = N3.frac (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed8273e7b00b297c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P04AtanShifted.hi) = q11EdgeS000G011082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P04AtanShifted.lo) = q11EdgeS000G011082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P04AtanValue_exact : atanI q11EdgeS000G011082P04AtanArgument = q11EdgeS000G011082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P04AtanArgument q11EdgeS000G011082P04AtanMagnitude q11EdgeS000G011082P04AtanPositive q11EdgeS000G011082P04AtanValue
    q11EdgeS000G011082P04AtanMagnitude_exact q11EdgeS000G011082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P04AtanArgument = N3.frac (2070412451834534860019) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (0 : Int) * 25249019025000000000 ≤ (2070412451834534860019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070412451834534860019 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P04AtanPositive.lo = N3.frac (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d0d7ed8b48bad08c
  have hBridge10 : q11EdgeS000G011082P04AtanPositive.hi = N3.frac (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ed8273e7b00b297c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713700766420 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 254053843597214992182255685094154916586463740662245931572625730492604139663771733204614002396768639844008212553997939396909134166650036934384370469530705742201263275114496 rfl
  have hInt13 : (561073348335833634434088918348082143500949885782187263113826154877646662971637374105638042741380887622110756243546594153657074390351140436766076362110581696408475823538721 : Int) * 1099511627776 < ((1713700766420 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 105931214832183715177959475778890014594197003878793749682928126137987527472577303232683119939218549508681461973653289603604028238402227543367542433944494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P04AtanPositive.lo) = N3.frac (1713700766420) 1099511627776 := root129_rdn_cert (1713700766420 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713700766422 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 254053845576261815476808179411673865457945373497258440911536670802578277408646301721870124229678263743390659499163093539463145481470008628241751739811647210190240871350271 rfl
  have hInt17 : (561073348336161038939247807072277026439841567661120406254952695336759306262192731381009780451314249501203107119683721025158912479469993216813706071127427445486383337274847 : Int) * 1099511627776 ≤ (1713700766422 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 105931212853136891883406981461371065722715371043781240344017185828013389727702734715426998106308925609299015028488135461050016923582255849510161163663552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G011082P04AtanPositive.hi) = N3.frac (1713700766422) 1099511627776 := root129_rup_cert (1713700766422 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P04AtanValue.lo = N3.frac (428425191605) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G011082P04AtanValue.hi = N3.frac (856850383211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713700766420 : Int) * 274877906944 = (428425191605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P04AtanPositive.lo) = q11EdgeS000G011082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713700766422 : Int) * 549755813888 = (856850383211 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P04AtanPositive.hi) = q11EdgeS000G011082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P04 : EV := ⟨⟨((-867515275819 : Rat) / 1099511627776), ((-108439409323 : Rat) / 137438953472)⟩, ⟨((1109628988753 : Rat) / 2199023255552), ((1109628990243 : Rat) / 2199023255552)⟩, ⟨((428425191605 : Rat) / 274877906944), ((856850383211 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G011082P04AtU_exact : edge q11EdgeS000G011082P04U q11EdgeS000G011082Y = q11EdgeS000G011082P04 := by
  refine q11Edge082_exact q11EdgeS000G011082P04U q11EdgeS000G011082Y q11EdgeS000G011082P04LogArgument q11EdgeS000G011082P04AtanArgument q11EdgeS000G011082P04LogValue q11EdgeS000G011082P04AtanValue q11EdgeS000G011082P04
    q11EdgeS000G011082P04LogArgument_exact q11EdgeS000G011082P04AtanArgument_exact q11EdgeS000G011082P04LogValue_exact q11EdgeS000G011082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P04U = N3.frac (2070412451834534860019) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (2070412451834534860019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070412451834534860019 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P04LogValue.lo = N3.frac (1109628988753) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082P04LogValue.hi = N3.frac (1109628990243) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1109628988753 : Int) * (2199023255552 : Int) = (1109628988753 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.lo) = N3.frac (1109628988753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109628990243 : Int) * (2199023255552 : Int) = (1109628990243 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.hi) = N3.frac (1109628990243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P04AtanValue.lo = N3.frac (428425191605) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G011082P04AtanValue.hi = N3.frac (856850383211) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1109628988753 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089394266799 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1089394266799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2070412451834534860019 : Int) * (-1089394266799 : Int) * (2748992933527801330034865602560000 : Int) = (-2255495454937803006297604604209181 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2255495454937803006297604604209181) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (428425191605 : Int) * (1073825364659297394544869376 : Int) = (33804111917574735266015625 : Int) * 250019450825475481 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.lo) = N3.frac (33804111917574735266015625) (1073825364659297394544869376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073825364659297394544869376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2255495454937803006297604604209181 : Int) * 1073825364659297394544869376 + (33804111917574735266015625 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-2168956928428811684016604604209181 : Int) * 2748992933527801330034865602560000 * 1073825364659297394544869376 := rfl
  have hBridge57 : ((q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.lo)) = N3.frac (-2168956928428811684016604604209181) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109628990243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089394265309 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089394265309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2070412451834534860019 : Int) * (-1089394265309 : Int) * (2748992933527801330034865602560000 : Int) = (-2255495451852888453064147662780871 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.hi) - (1 : Rat))) = N3.frac (-2255495451852888453064147662780871) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (856850383211 : Int) * (2147650729318594789089738752 : Int) = (67608223835228373716484375 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.hi) = N3.frac (67608223835228373716484375) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2255495451852888453064147662780871 : Int) * 2147650729318594789089738752 + (67608223835228373716484375 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-2168956925343796134707047662780871 : Int) * 2748992933527801330034865602560000 * 2147650729318594789089738752 := rfl
  have hBridge77 : ((q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.hi)) = N3.frac (-2168956925343796134707047662780871) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-867515275819 : Int) * 2748992933527801330034865602560000 ≤ (-2168956928428811684016604604209181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1056638699366791904821209982828544 rfl
  have hInt80 : (-2168956928428811684016604604209181 : Int) * 1099511627776 < ((-867515275819 : Int)+1) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692354234161009425213655619731455 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.lo))) = N3.frac (-867515275819) 1099511627776 := root129_rdn_cert (-867515275819 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-867515274584 : Int)-1) * 2748992933527801330034865602560000 < (-2168956925343796134707047662780871 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809827061681696224998074932527103 rfl
  have hInt84 : (-2168956925343796134707047662780871 : Int) * 1099511627776 ≤ (-867515274584 : Int) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1939165871846105105036790670032896 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.hi))) = N3.frac (-867515274584) 1099511627776 := root129_rup_cert (-867515274584 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P04.g.lo = N3.frac (-867515275819) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-867515275819 : Int) * 1099511627776 = (-867515275819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.lo))) = q11EdgeS000G011082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P04.g.hi = N3.frac (-108439409323) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-867515274584 : Int) * 137438953472 = (-108439409323 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P04AtanValue.hi))) = q11EdgeS000G011082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P04.l.lo = N3.frac (1109628988753) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1109628988753 : Int) * 2199023255552 = (1109628988753 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.lo) = q11EdgeS000G011082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P04.l.hi = N3.frac (1109628990243) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109628990243 : Int) * 2199023255552 = (1109628990243 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P04LogValue.hi) = q11EdgeS000G011082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P04.a.lo = N3.frac (428425191605) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428425191605 : Int) * 274877906944 = (428425191605 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G011082P04AtanValue.lo = q11EdgeS000G011082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P04.a.hi = N3.frac (856850383211) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856850383211 : Int) * 549755813888 = (856850383211 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G011082P04AtanValue.hi = q11EdgeS000G011082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P04_exact : edge (q11EdgeS000G011082X - pinnedEdge 4) q11EdgeS000G011082Y = q11EdgeS000G011082P04 := by
  rw [q11EdgeS000G011082P04U_exact]
  exact q11EdgeS000G011082P04AtU_exact

end Li2Lean.P0.Q11Data
end
