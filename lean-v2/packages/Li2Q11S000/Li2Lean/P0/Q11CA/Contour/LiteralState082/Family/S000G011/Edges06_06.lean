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
def q11EdgeS000G011082P06U : Rat := ((1757888138302690508769 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082P06LogArgument : Rat := ((3090808219747023965742666708342836065895361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082P06AtanArgument : Rat := ((585962712767563502923 : Rat) / 8416339675000000000)
theorem q11EdgeS000G011082P06U_exact : q11EdgeS000G011082X - pinnedEdge 6 = q11EdgeS000G011082P06U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (32 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (1757888138302690508769 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 6) = N3.frac (1757888138302690508769) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P06U = N3.frac (1757888138302690508769) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1757888138302690508769 : Int) * 1250097254127377405000 = (1757888138302690508769 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 6) = q11EdgeS000G011082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P06LogArgument_exact : q11EdgeS000G011082P06U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P06LogArgument := by
  have hBridge1 : q11EdgeS000G011082P06U = N3.frac (1757888138302690508769) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1757888138302690508769 : Int) * (1757888138302690508769 : Int) * (1562743144776808804440516743304534025000000 : Int) = (3090170706785299153792041708342836065895361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082P06U * q11EdgeS000G011082P06U) = N3.frac (3090170706785299153792041708342836065895361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06U ^ 2) = (q11EdgeS000G011082P06U * q11EdgeS000G011082P06U) := pow_two q11EdgeS000G011082P06U
  have hBridge8 : (q11EdgeS000G011082P06U ^ 2) = N3.frac (3090170706785299153792041708342836065895361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3090170706785299153792041708342836065895361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (3090808219747023965742666708342836065895361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P06U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (3090808219747023965742666708342836065895361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P06LogArgument = N3.frac (3090808219747023965742666708342836065895361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3090808219747023965742666708342836065895361 : Int) * 1562743144776808804440516743304534025000000 = (3090808219747023965742666708342836065895361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082P06U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P06AtanArgument_exact : q11EdgeS000G011082P06U / q11EdgeS000G011082Y = q11EdgeS000G011082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P06U = N3.frac (1757888138302690508769) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1757888138302690508769 : Int) * 250019450825475481 * (8416339675000000000 : Int) = (585962712767563502923 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P06U / q11EdgeS000G011082Y) = N3.frac (585962712767563502923) (8416339675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P06AtanArgument = N3.frac (585962712767563502923) (8416339675000000000) := rfl
  have hInt10 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (585962712767563502923 : Int) * 8416339675000000000 = (585962712767563502923 : Int) * 8416339675000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P06U / q11EdgeS000G011082Y) = q11EdgeS000G011082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P06LogK : Int := 1
def q11EdgeS000G011082P06LogDown : Rat := ((1087312265037 : Rat) / 1099511627776)
def q11EdgeS000G011082P06LogUp : Rat := ((543656132519 : Rat) / 549755813888)
def q11EdgeS000G011082P06LogY : Rat := ((-12199362739 : Rat) / 2186823892813)
theorem q11EdgeS000G011082P06LogK_exact : logRed q11EdgeS000G011082P06LogArgument = q11EdgeS000G011082P06LogK := by
  have hBridge1 : q11EdgeS000G011082P06LogArgument = N3.frac (3090808219747023965742666708342836065895361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-277482238800677739133425658265539034461759 : Int) * 3090808219747023965742666708342836065895361 + (548807004775842566798336685345601942884202 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P06LogArgument.num = (3090808219747023965742666708342836065895361 : Int) ∧ q11EdgeS000G011082P06LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (-277482238800677739133425658265539034461759) (548807004775842566798336685345601942884202) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3090808219747023965742666708342836065895361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3090808219747023965742666708342836065895361 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3090808219747023965742666708342836065895361 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3090808219747023965742666708342836065895361 : Int) * 1 * (3125486289553617608881033486609068050000000 : Int) = (3090808219747023965742666708342836065895361 : Int) * 1562743144776808804440516743304534025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P06LogArgument / pow2z (1 : Int)) = N3.frac (3090808219747023965742666708342836065895361) (3125486289553617608881033486609068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3125486289553617608881033486609068050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125486289553617608881033486609068049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3090808219747023965742666708342836065895361 : Int) * 3 ≤ (4 : Int) * 3125486289553617608881033486609068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3229520498973398538296133821407764002313917 rfl
  have hBridge42 : (q11EdgeS000G011082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3125486289553617608881033486609068050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125486289553617608881033486609068049999999 rfl
  have hInt45 : (2 : Int) * 3125486289553617608881033486609068050000000 ≤ (3090808219747023965742666708342836065895361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3021452080133836679465933151810372097686083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3090808219747023965742666708342836065895361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G011082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G011082P06LogDown_exact : rdn (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK) = q11EdgeS000G011082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogArgument = N3.frac (3090808219747023965742666708342836065895361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125486289553617608881033486609068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090808219747023965742666708342836065895361 : Int) * 1 * (3125486289553617608881033486609068050000000 : Int) = (3090808219747023965742666708342836065895361 : Int) * 1562743144776808804440516743304534025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK) = N3.frac (3090808219747023965742666708342836065895361) (3125486289553617608881033486609068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125486289553617608881033486609068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087312265037 : Int) * 3125486289553617608881033486609068050000000 ≤ (3090808219747023965742666708342836065895361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 858233535597845830724332291759604147147136 rfl
  have hInt18 : (3090808219747023965742666708342836065895361 : Int) * 1099511627776 < ((1087312265037 : Int)+1) * 3125486289553617608881033486609068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2267252753955771778156701194849463902852863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK)) = N3.frac (1087312265037) 1099511627776 := root129_rdn_cert (1087312265037 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P06LogDown = N3.frac (1087312265037) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087312265037 : Int) * 1099511627776 = (1087312265037 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK)) = q11EdgeS000G011082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P06LogUp_exact : rup (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK) = q11EdgeS000G011082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogArgument = N3.frac (3090808219747023965742666708342836065895361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125486289553617608881033486609068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3090808219747023965742666708342836065895361 : Int) * 1 * (3125486289553617608881033486609068050000000 : Int) = (3090808219747023965742666708342836065895361 : Int) * 1562743144776808804440516743304534025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK) = N3.frac (3090808219747023965742666708342836065895361) (3125486289553617608881033486609068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125486289553617608881033486609068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087312265038 : Int)-1) * 3125486289553617608881033486609068050000000 < (3090808219747023965742666708342836065895361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 858233535597845830724332291759604147147135 rfl
  have hInt18 : (3090808219747023965742666708342836065895361 : Int) * 1099511627776 ≤ (1087312265038 : Int) * 3125486289553617608881033486609068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2267252753955771778156701194849463902852864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK)) = N3.frac (1087312265038) 1099511627776 := root129_rup_cert (1087312265038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P06LogUp = N3.frac (543656132519) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087312265038 : Int) * 549755813888 = (543656132519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P06LogArgument / pow2z q11EdgeS000G011082P06LogK)) = q11EdgeS000G011082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P06LogY_exact : logCoordinate q11EdgeS000G011082P06LogDown = q11EdgeS000G011082P06LogY := by
  have hBridge1 : q11EdgeS000G011082P06LogDown = N3.frac (1087312265037) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087312265037 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12199362739 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P06LogDown - (1 : Rat)) = N3.frac (-12199362739) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087312265037 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186823892813 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P06LogDown + (1 : Rat)) = N3.frac (2186823892813) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12199362739 : Int) * 1099511627776 * (2186823892813 : Int) = (-12199362739 : Int) * 1099511627776 * (2186823892813 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P06LogDown - (1 : Rat)) / (q11EdgeS000G011082P06LogDown + (1 : Rat))) = N3.frac (-12199362739) (2186823892813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P06LogDown = ((q11EdgeS000G011082P06LogDown - (1 : Rat)) / (q11EdgeS000G011082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P06LogDown = N3.frac (-12199362739) (2186823892813) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt23 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12199362739 : Int) * 2186823892813 = (-12199362739 : Int) * 2186823892813 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P06LogDown = q11EdgeS000G011082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P06LogH0 : Rat := ((1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876 : Rat) / 1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255)
def q11EdgeS000G011082P06LogH1 : Rat := ((86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501 : Rat) / 258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895)
def q11EdgeS000G011082P06LogH2 : Rat := ((10827487978183104551745667841450869913414282938628740038382372518802916499616 : Rat) / 54136236470966966873637765054572035233328293291499014477159083856580910758455)
def q11EdgeS000G011082P06LogH3 : Rat := ((323446836470114570501506576699757757072035240593385 : Rat) / 2264073052371508046059366989027846753541164571781139)
def q11EdgeS000G011082P06LogH4 : Rat := ((52605525540016975757821748 : Rat) / 473437675079602527992243931)
def q11EdgeS000G011082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P06LogP1 : Rat := ((148824451237701582121 : Rat) / 4782198738177803313052969)
def q11EdgeS000G011082P06LogP2 : Rat := ((22148717286203015978480523284826506858641 : Rat) / 22869424771429374202619868576038856096375399714961)
def q11EdgeS000G011082P06LogP3 : Rat := ((3296270695738158868422790154943684787872222024387823399957561 : Rat) / 109366134284781751259874272837519263097632915740402049448806230013294769209)
def q11EdgeS000G011082P06LogP4 : Rat := ((490565677424148292819852755673443112235431504664373876968404507781468613956366881 : Rat) / 523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521)
def q11EdgeS000G011082P06LogP5 : Rat := ((73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601 : Rat) / 2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849)
def q11EdgeS000G011082P06LogP6 : Rat := ((10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721 : Rat) / 11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681)
theorem q11EdgeS000G011082P06LogH6_exact : hsum (q11EdgeS000G011082P06LogY ^ 2) 6 0 = q11EdgeS000G011082P06LogH6 := by
  have hBridge1 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt2 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge6 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge8 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P06LogH5_exact : hsum (q11EdgeS000G011082P06LogY ^ 2) 5 1 = q11EdgeS000G011082P06LogH5 := by
  have hBridge1 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt2 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge6 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge8 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148824451237701582121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4782198738177803313052969 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH6)) = q11EdgeS000G011082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 5 0 q11EdgeS000G011082P06LogH6 q11EdgeS000G011082P06LogH5 q11EdgeS000G011082P06LogH6_exact hBridge32
theorem q11EdgeS000G011082P06LogH4_exact : hsum (q11EdgeS000G011082P06LogY ^ 2) 4 2 = q11EdgeS000G011082P06LogH4 := by
  have hBridge1 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt2 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge6 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge8 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogH4 = N3.frac (52605525540016975757821748) (473437675079602527992243931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52604186119955836443582659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148824451237701582121 : Int) * (1 : Int) * (52604186119955836443582659 : Int) = (148824451237701582121 : Int) * 4782198738177803313052969 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH5) = N3.frac (148824451237701582121) (52604186119955836443582659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52604186119955836443582659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473437675079602527992243931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52604186119955836443582659 + (148824451237701582121 : Int) * 9) * (473437675079602527992243931 : Int) = (52605525540016975757821748 : Int) * 9 * 52604186119955836443582659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH5)) = N3.frac (52605525540016975757821748) (473437675079602527992243931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473437675079602527992243931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473437675079602527992243931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52605525540016975757821748 : Int) * 473437675079602527992243931 = (52605525540016975757821748 : Int) * 473437675079602527992243931 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH5)) = q11EdgeS000G011082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 4 1 q11EdgeS000G011082P06LogH5 q11EdgeS000G011082P06LogH4 q11EdgeS000G011082P06LogH5_exact hBridge32
theorem q11EdgeS000G011082P06LogH3_exact : hsum (q11EdgeS000G011082P06LogY ^ 2) 3 3 = q11EdgeS000G011082P06LogH3 := by
  have hBridge1 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt2 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge6 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge8 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogH3 = N3.frac (323446836470114570501506576699757757072035240593385) (2264073052371508046059366989027846753541164571781139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P06LogH4 = N3.frac (52605525540016975757821748) (473437675079602527992243931) := rfl
  have hInt19 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473437675079602527992243931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2264073052371508046059366989027846753541164571781139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148824451237701582121 : Int) * (52605525540016975757821748 : Int) * (2264073052371508046059366989027846753541164571781139 : Int) = (7828988470563921597006838636792280440301767508 : Int) * 4782198738177803313052969 * 473437675079602527992243931 := rfl
  have hBridge23 : ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH4) = N3.frac (7828988470563921597006838636792280440301767508) (2264073052371508046059366989027846753541164571781139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2264073052371508046059366989027846753541164571781139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2264073052371508046059366989027846753541164571781139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2264073052371508046059366989027846753541164571781139 + (7828988470563921597006838636792280440301767508 : Int) * 7) * (2264073052371508046059366989027846753541164571781139 : Int) = (323446836470114570501506576699757757072035240593385 : Int) * 7 * 2264073052371508046059366989027846753541164571781139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH4)) = N3.frac (323446836470114570501506576699757757072035240593385) (2264073052371508046059366989027846753541164571781139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2264073052371508046059366989027846753541164571781139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2264073052371508046059366989027846753541164571781139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323446836470114570501506576699757757072035240593385 : Int) * 2264073052371508046059366989027846753541164571781139 = (323446836470114570501506576699757757072035240593385 : Int) * 2264073052371508046059366989027846753541164571781139 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH4)) = q11EdgeS000G011082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 3 2 q11EdgeS000G011082P06LogH4 q11EdgeS000G011082P06LogH3 q11EdgeS000G011082P06LogH4_exact hBridge32
theorem q11EdgeS000G011082P06LogH2_exact : hsum (q11EdgeS000G011082P06LogY ^ 2) 2 4 = q11EdgeS000G011082P06LogH2 := by
  have hBridge1 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt2 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge6 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge8 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogH2 = N3.frac (10827487978183104551745667841450869913414282938628740038382372518802916499616) (54136236470966966873637765054572035233328293291499014477159083856580910758455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P06LogH3 = N3.frac (323446836470114570501506576699757757072035240593385) (2264073052371508046059366989027846753541164571781139) := rfl
  have hInt19 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2264073052371508046059366989027846753541164571781139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10827247294193393374727553010914407046665658658299802895431816771316182151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148824451237701582121 : Int) * (323446836470114570501506576699757757072035240593385 : Int) * (10827247294193393374727553010914407046665658658299802895431816771316182151691 : Int) = (48136797942235403622966107292573349724856065787428590111149497346869585 : Int) * 4782198738177803313052969 * 2264073052371508046059366989027846753541164571781139 := rfl
  have hBridge23 : ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH3) = N3.frac (48136797942235403622966107292573349724856065787428590111149497346869585) (10827247294193393374727553010914407046665658658299802895431816771316182151691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10827247294193393374727553010914407046665658658299802895431816771316182151691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54136236470966966873637765054572035233328293291499014477159083856580910758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10827247294193393374727553010914407046665658658299802895431816771316182151691 + (48136797942235403622966107292573349724856065787428590111149497346869585 : Int) * 5) * (54136236470966966873637765054572035233328293291499014477159083856580910758455 : Int) = (10827487978183104551745667841450869913414282938628740038382372518802916499616 : Int) * 5 * 10827247294193393374727553010914407046665658658299802895431816771316182151691 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH3)) = N3.frac (10827487978183104551745667841450869913414282938628740038382372518802916499616) (54136236470966966873637765054572035233328293291499014477159083856580910758455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54136236470966966873637765054572035233328293291499014477159083856580910758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54136236470966966873637765054572035233328293291499014477159083856580910758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10827487978183104551745667841450869913414282938628740038382372518802916499616 : Int) * 54136236470966966873637765054572035233328293291499014477159083856580910758455 = (10827487978183104551745667841450869913414282938628740038382372518802916499616 : Int) * 54136236470966966873637765054572035233328293291499014477159083856580910758455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH3)) = q11EdgeS000G011082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 2 3 q11EdgeS000G011082P06LogH3 q11EdgeS000G011082P06LogH2 q11EdgeS000G011082P06LogH3_exact hBridge32
theorem q11EdgeS000G011082P06LogH1_exact : hsum (q11EdgeS000G011082P06LogY ^ 2) 1 5 = q11EdgeS000G011082P06LogH1 := by
  have hBridge1 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt2 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge6 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge8 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogH1 = N3.frac (86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501) (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P06LogH2 = N3.frac (10827487978183104551745667841450869913414282938628740038382372518802916499616) (54136236470966966873637765054572035233328293291499014477159083856580910758455) := rfl
  have hInt19 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54136236470966966873637765054572035233328293291499014477159083856580910758455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148824451237701582121 : Int) * (10827487978183104551745667841450869913414282938628740038382372518802916499616 : Int) * (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) = (1611394956635911535199381591113782516656920956410422264464764171552639438531237983763778488965536 : Int) * 4782198738177803313052969 * 54136236470966966873637765054572035233328293291499014477159083856580910758455 := rfl
  have hBridge23 : ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH2) = N3.frac (1611394956635911535199381591113782516656920956410422264464764171552639438531237983763778488965536) (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 + (1611394956635911535199381591113782516656920956410422264464764171552639438531237983763778488965536 : Int) * 3) * (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) = (86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501 : Int) * 3 * 258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH2)) = N3.frac (86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501) (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501 : Int) * 258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 = (86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501 : Int) * 258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH2)) = q11EdgeS000G011082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 1 4 q11EdgeS000G011082P06LogH2 q11EdgeS000G011082P06LogH1 q11EdgeS000G011082P06LogH2_exact hBridge32
theorem q11EdgeS000G011082P06LogH0_exact : hsum (q11EdgeS000G011082P06LogY ^ 2) 0 6 = q11EdgeS000G011082P06LogH0 := by
  have hBridge1 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt2 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge6 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge8 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P06LogH0 = N3.frac (1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876) (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P06LogH1 = N3.frac (86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501) (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895) := rfl
  have hInt19 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (148824451237701582121 : Int) * (86298358642007770852720273663737641875804107639994603041948553604774440525958419947317055786282166501 : Int) * (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) = (12843305867611168418540616768243551486723683123207441015778224099447157612650375349849845541668406390208804576815246728621 : Int) * 4782198738177803313052969 * 258890241741153404823555222846439584279862352157114577859052266521808663659559666127999876023379602895 := rfl
  have hBridge23 : ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH1) = N3.frac (12843305867611168418540616768243551486723683123207441015778224099447157612650375349849845541668406390208804576815246728621) (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 + (12843305867611168418540616768243551486723683123207441015778224099447157612650375349849845541668406390208804576815246728621 : Int) * 1) * (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) = (1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876 : Int) * 1 * 1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH1)) = N3.frac (1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876) (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876 : Int) * 1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 = (1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876 : Int) * 1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P06LogY ^ 2) * q11EdgeS000G011082P06LogH1)) = q11EdgeS000G011082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 0 5 q11EdgeS000G011082P06LogH1 q11EdgeS000G011082P06LogH0 q11EdgeS000G011082P06LogH1_exact hBridge32
theorem q11EdgeS000G011082P06LogP0_exact : (q11EdgeS000G011082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P06LogP0 := by
  have hBridge1 : q11EdgeS000G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P06LogP1_exact : (q11EdgeS000G011082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P06LogP1 := by
  have hBridge1 : q11EdgeS000G011082P06LogP1 = N3.frac (148824451237701582121) (4782198738177803313052969) := rfl
  have hBridge2 : q11EdgeS000G011082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt4 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge8 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge10 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (148824451237701582121 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 1 * 4782198738177803313052969 := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogP0 * (q11EdgeS000G011082P06LogY ^ 2)) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148824451237701582121 : Int) * 4782198738177803313052969 = (148824451237701582121 : Int) * 4782198738177803313052969 := rfl
  have hBridge19 : (q11EdgeS000G011082P06LogP0 * (q11EdgeS000G011082P06LogY ^ 2)) = q11EdgeS000G011082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 0 q11EdgeS000G011082P06LogP0 q11EdgeS000G011082P06LogP1 q11EdgeS000G011082P06LogP0_exact hBridge19
theorem q11EdgeS000G011082P06LogP2_exact : (q11EdgeS000G011082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P06LogP2 := by
  have hBridge1 : q11EdgeS000G011082P06LogP2 = N3.frac (22148717286203015978480523284826506858641) (22869424771429374202619868576038856096375399714961) := rfl
  have hBridge2 : q11EdgeS000G011082P06LogP1 = N3.frac (148824451237701582121) (4782198738177803313052969) := rfl
  have hBridge3 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt4 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge8 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge10 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge9.trans hBridge8
  have hInt11 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22869424771429374202619868576038856096375399714961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148824451237701582121 : Int) * (148824451237701582121 : Int) * (22869424771429374202619868576038856096375399714961 : Int) = (22148717286203015978480523284826506858641 : Int) * 4782198738177803313052969 * 4782198738177803313052969 := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogP1 * (q11EdgeS000G011082P06LogY ^ 2)) = N3.frac (22148717286203015978480523284826506858641) (22869424771429374202619868576038856096375399714961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22869424771429374202619868576038856096375399714961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22869424771429374202619868576038856096375399714961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22148717286203015978480523284826506858641 : Int) * 22869424771429374202619868576038856096375399714961 = (22148717286203015978480523284826506858641 : Int) * 22869424771429374202619868576038856096375399714961 := rfl
  have hBridge19 : (q11EdgeS000G011082P06LogP1 * (q11EdgeS000G011082P06LogY ^ 2)) = q11EdgeS000G011082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 1 q11EdgeS000G011082P06LogP1 q11EdgeS000G011082P06LogP2 q11EdgeS000G011082P06LogP1_exact hBridge19
theorem q11EdgeS000G011082P06LogP3_exact : (q11EdgeS000G011082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P06LogP3 := by
  have hBridge1 : q11EdgeS000G011082P06LogP3 = N3.frac (3296270695738158868422790154943684787872222024387823399957561) (109366134284781751259874272837519263097632915740402049448806230013294769209) := rfl
  have hBridge2 : q11EdgeS000G011082P06LogP2 = N3.frac (22148717286203015978480523284826506858641) (22869424771429374202619868576038856096375399714961) := rfl
  have hBridge3 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt4 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge8 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge10 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge9.trans hBridge8
  have hInt11 : (22869424771429374202619868576038856096375399714961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109366134284781751259874272837519263097632915740402049448806230013294769209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22148717286203015978480523284826506858641 : Int) * (148824451237701582121 : Int) * (109366134284781751259874272837519263097632915740402049448806230013294769209 : Int) = (3296270695738158868422790154943684787872222024387823399957561 : Int) * 22869424771429374202619868576038856096375399714961 * 4782198738177803313052969 := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogP2 * (q11EdgeS000G011082P06LogY ^ 2)) = N3.frac (3296270695738158868422790154943684787872222024387823399957561) (109366134284781751259874272837519263097632915740402049448806230013294769209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109366134284781751259874272837519263097632915740402049448806230013294769209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109366134284781751259874272837519263097632915740402049448806230013294769209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3296270695738158868422790154943684787872222024387823399957561 : Int) * 109366134284781751259874272837519263097632915740402049448806230013294769209 = (3296270695738158868422790154943684787872222024387823399957561 : Int) * 109366134284781751259874272837519263097632915740402049448806230013294769209 := rfl
  have hBridge19 : (q11EdgeS000G011082P06LogP2 * (q11EdgeS000G011082P06LogY ^ 2)) = q11EdgeS000G011082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 2 q11EdgeS000G011082P06LogP2 q11EdgeS000G011082P06LogP3 q11EdgeS000G011082P06LogP2_exact hBridge19
theorem q11EdgeS000G011082P06LogP4_exact : (q11EdgeS000G011082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P06LogP4 := by
  have hBridge1 : q11EdgeS000G011082P06LogP4 = N3.frac (490565677424148292819852755673443112235431504664373876968404507781468613956366881) (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521) := rfl
  have hBridge2 : q11EdgeS000G011082P06LogP3 = N3.frac (3296270695738158868422790154943684787872222024387823399957561) (109366134284781751259874272837519263097632915740402049448806230013294769209) := rfl
  have hBridge3 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt4 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge8 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge10 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge9.trans hBridge8
  have hInt11 : (109366134284781751259874272837519263097632915740402049448806230013294769209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3296270695738158868422790154943684787872222024387823399957561 : Int) * (148824451237701582121 : Int) * (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 : Int) = (490565677424148292819852755673443112235431504664373876968404507781468613956366881 : Int) * 109366134284781751259874272837519263097632915740402049448806230013294769209 * 4782198738177803313052969 := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogP3 * (q11EdgeS000G011082P06LogY ^ 2)) = N3.frac (490565677424148292819852755673443112235431504664373876968404507781468613956366881) (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490565677424148292819852755673443112235431504664373876968404507781468613956366881 : Int) * 523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 = (490565677424148292819852755673443112235431504664373876968404507781468613956366881 : Int) * 523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 := rfl
  have hBridge19 : (q11EdgeS000G011082P06LogP3 * (q11EdgeS000G011082P06LogY ^ 2)) = q11EdgeS000G011082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 3 q11EdgeS000G011082P06LogP3 q11EdgeS000G011082P06LogP4 q11EdgeS000G011082P06LogP3_exact hBridge19
theorem q11EdgeS000G011082P06LogP5_exact : (q11EdgeS000G011082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P06LogP5 := by
  have hBridge1 : q11EdgeS000G011082P06LogP5 = N3.frac (73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601) (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849) := rfl
  have hBridge2 : q11EdgeS000G011082P06LogP4 = N3.frac (490565677424148292819852755673443112235431504664373876968404507781468613956366881) (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521) := rfl
  have hBridge3 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt4 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge8 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge10 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge9.trans hBridge8
  have hInt11 : (523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490565677424148292819852755673443112235431504664373876968404507781468613956366881 : Int) * (148824451237701582121 : Int) * (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 : Int) = (73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601 : Int) * 523010589376067484492030753225130473292651216479019349210206599033956896281938719450504800047231521 * 4782198738177803313052969 := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogP4 * (q11EdgeS000G011082P06LogY ^ 2)) = N3.frac (73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601) (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601 : Int) * 2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 = (73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601 : Int) * 2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 := rfl
  have hBridge19 : (q11EdgeS000G011082P06LogP4 * (q11EdgeS000G011082P06LogY ^ 2)) = q11EdgeS000G011082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 4 q11EdgeS000G011082P06LogP4 q11EdgeS000G011082P06LogP5 q11EdgeS000G011082P06LogP4_exact hBridge19
theorem q11EdgeS000G011082P06LogP6_exact : (q11EdgeS000G011082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P06LogP6 := by
  have hBridge1 : q11EdgeS000G011082P06LogP6 = N3.frac (10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721) (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681) := rfl
  have hBridge2 : q11EdgeS000G011082P06LogP5 = N3.frac (73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601) (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849) := rfl
  have hBridge3 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hInt4 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge8 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge10 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge9.trans hBridge8
  have hInt11 : (2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73008167738700201479482009438137490920008563031631623190413606875754649074550584281740719874826134601 : Int) * (148824451237701582121 : Int) * (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 : Int) = (10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721 : Int) * 2501140580567859147293474788693328487872831362096404476153919572185816531176899805351895857469248225121394607665530879435849 * 4782198738177803313052969 := rfl
  have hBridge15 : (q11EdgeS000G011082P06LogP5 * (q11EdgeS000G011082P06LogY ^ 2)) = N3.frac (10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721) (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721 : Int) * 11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 = (10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721 : Int) * 11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 := rfl
  have hBridge19 : (q11EdgeS000G011082P06LogP5 * (q11EdgeS000G011082P06LogY ^ 2)) = q11EdgeS000G011082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06LogY ^ 2) 5 q11EdgeS000G011082P06LogP5 q11EdgeS000G011082P06LogP6 q11EdgeS000G011082P06LogP5_exact hBridge19
def q11EdgeS000G011082P06LogPositive : QI := ⟨((749855839719 : Rat) / 1099511627776), ((749855839721 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P06LogPositive_exact : logPos q11EdgeS000G011082P06LogArgument q11EdgeS000G011082P06LogK = q11EdgeS000G011082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P06LogArgument q11EdgeS000G011082P06LogK q11EdgeS000G011082P06LogDown q11EdgeS000G011082P06LogUp q11EdgeS000G011082P06LogY q11EdgeS000G011082P06LogH0 q11EdgeS000G011082P06LogP6 q11EdgeS000G011082P06LogPositive
    q11EdgeS000G011082P06LogDown_exact q11EdgeS000G011082P06LogUp_exact q11EdgeS000G011082P06LogY_exact q11EdgeS000G011082P06LogH0_exact q11EdgeS000G011082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P06LogDown = N3.frac (1087312265037) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P06LogUp = N3.frac (543656132519) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082P06LogY = N3.frac (-12199362739) (2186823892813) := rfl
  have hBridge7 : q11EdgeS000G011082P06LogH0 = N3.frac (1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876) (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255) := rfl
  have hBridge8 : q11EdgeS000G011082P06LogP6 = N3.frac (10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721) (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087312265037 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087312265036 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186823892813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186823892812 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12199362739 : Int) * 1 < (0 : Int) * 2186823892813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12199362738 rfl
  have hBridge16 : q11EdgeS000G011082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082P06LogY) = N3.frac (12199362739) (2186823892813) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12199362739) (2186823892813))
  have hInt18 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12199362739 : Int) * (1238077430686957889078688561019965845048538247920843423137205966456078630090178054024538299292819539841480539599014600567473876 : Int) * (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 : Int) = (-15103755675919329245288648270292499165137785148101881477673240951752769519976282362142481520071252744593283661377832719279809058230306364 : Int) * 2186823892813 * 1238064587381090277910270020403197601497051524237720215696190188231979182932565403649188449447277871435090330794437785320745255 := rfl
  have hBridge22 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0) = N3.frac (-15103755675919329245288648270292499165137785148101881477673240951752769519976282362142481520071252744593283661377832719279809058230306364) (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15103755675919329245288648270292499165137785148101881477673240951752769519976282362142481520071252744593283661377832719279809058230306364 : Int) * (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 : Int) = (-30207511351838658490577296540584998330275570296203762955346481903505539039952564724284963040142505489186567322755665438559618116460612728 : Int) * 1 * 2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) = N3.frac (-30207511351838658490577296540584998330275570296203762955346481903505539039952564724284963040142505489186567322755665438559618116460612728) (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26156494145711763940939321662391395534069536782417056866012307333033163141068598541157732003331049054128523168351496408962983501946561678167238378477449747310653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12199362739 : Int) * (10865400499582125918017686630781969111689295175692779243038762506630638853950652738301114320530511728601570325456601068721 : Int) * (26156494145711763940939321662391395534069536782417056866012307333033163141068598541157732003331049054128523168351496408962983501946561678167238378477449747310653 : Int) = (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819 : Int) * 2186823892813 * 11960951328396914419184802943242285895609539256527613175746004617527592563461285700578813105797398156062965891298349295397868976999495028320574485681 := rfl
  have hBridge32 : ((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) = N3.frac (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819) (26156494145711763940939321662391395534069536782417056866012307333033163141068598541157732003331049054128523168351496408962983501946561678167238378477449747310653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186823892813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12199362739 : Int) * (-12199362739 : Int) * (4782198738177803313052969 : Int) = (148824451237701582121 : Int) * 2186823892813 * 2186823892813 := rfl
  have hBridge37 : (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) = N3.frac (148824451237701582121) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082P06LogY ^ 2) = (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogY) := pow_two q11EdgeS000G011082P06LogY
  have hBridge39 : (q11EdgeS000G011082P06LogY ^ 2) = N3.frac (148824451237701582121) (4782198738177803313052969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4782198738177803313052969 - (148824451237701582121 : Int) * 1) * (4782198738177803313052969 : Int) = (4782049913726565611470848 : Int) * 1 * 4782198738177803313052969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2)) = N3.frac (4782049913726565611470848) (4782198738177803313052969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26156494145711763940939321662391395534069536782417056866012307333033163141068598541157732003331049054128523168351496408962983501946561678167238378477449747310653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4782198738177803313052969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26155680142342045981129606594566277894157055526032382521286693280194142167675778285023688016165444902729911725234834761332646938160765974890268796185493662334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4782049913726565611470848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819 : Int) * 4782198738177803313052969 * (26155680142342045981129606594566277894157055526032382521286693280194142167675778285023688016165444902729911725234834761332646938160765974890268796185493662334976 : Int) = (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819 : Int) * 26156494145711763940939321662391395534069536782417056866012307333033163141068598541157732003331049054128523168351496408962983501946561678167238378477449747310653 * (4782049913726565611470848 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))) = N3.frac (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819) (26155680142342045981129606594566277894157055526032382521286693280194142167675778285023688016165444902729911725234834761332646938160765974890268796185493662334976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26155680142342045981129606594566277894157055526032382521286693280194142167675778285023688016165444902729911725234834761332646938160765974890268796185493662334976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819 : Int) * (13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 : Int) = (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819 : Int) * 1 * 26155680142342045981129606594566277894157055526032382521286693280194142167675778285023688016165444902729911725234834761332646938160765974890268796185493662334976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2)))) = N3.frac (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819) (13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G011082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G011082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G011082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543656132519 : Int) * 1099511627776 - (1087312265037 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G011082P06LogUp - q11EdgeS000G011082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087312265037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087312265037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087312265037 : Int) = (1 : Int) * 1099511627776 * (1087312265037 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082P06LogUp - q11EdgeS000G011082P06LogDown) / q11EdgeS000G011082P06LogDown) = N3.frac (1) (1087312265037) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30207511351838658490577296540584998330275570296203762955346481903505539039952564724284963040142505489186567322755665438559618116460612728 : Int) * 13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 - (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819 : Int) * 2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315) * (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 : Int) = (-8025212614108572676736839419862350249446340611473501520645011154252309601352608394579663808367881960932504078480801462064604721808702291677645255333447984372453 : Int) * 2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 * 13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) = N3.frac (-8025212614108572676736839419862350249446340611473501520645011154252309601352608394579663808367881960932504078480801462064604721808702291677645255333447984372453) (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (68596001044693590591532152304703964432651426979626705106295019646200076066120519908728735012488339884288079494853778451599864082281214171360243978033168384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8025212614108572676736839419862350249446340611473501520645011154252309601352608394579663808367881960932504078480801462064604721808702291677645255333447984372453 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840) * (68596001044693590591532152304703964432651426979626705106295019646200076066120519908728735012488339884288079494853778451599864082281214171360243978033168384000000000000000000000 : Int) = (46781780806438944550164360869501904293412842757712975316109930173298161328104009149895359114954259366601543785501949852046895566284661611172679480137948211547431437100896169003 : Int) * 719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) + ((q11EdgeS000G011082P06LogK : Rat) * L2.lo)) = N3.frac (46781780806438944550164360869501904293412842757712975316109930173298161328104009149895359114954259366601543785501949852046895566284661611172679480137948211547431437100896169003) (68596001044693590591532152304703964432651426979626705106295019646200076066120519908728735012488339884288079494853778451599864082281214171360243978033168384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30207511351838658490577296540584998330275570296203762955346481903505539039952564724284963040142505489186567322755665438559618116460612728 : Int) * 13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 + (132550961998914171994671135026540004414191316911518949608879704456060056070651255960358932204059227494504477605263362239342545786819 : Int) * 2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315) * (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 : Int) = (-8025212614108572676736839405281744429565781692059676667725610668691264741085523937602896318201275793160865922841318919618089697413209755098675409005767947822363 : Int) * 2707429220530636438283924708730089514738646890775166544501088652362671938716171725276844960828531653017796772036188328582850526345398352315 * 13077840071171022990564803297283138947078527763016191260643346640097071083837889142511844008082722451364955862617417380666323469080382987445134398092746831167488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) = N3.frac (-8025212614108572676736839405281744429565781692059676667725610668691264741085523937602896318201275793160865922841318919618089697413209755098675409005767947822363) (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087312265037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (239760401304802088160354727116857547363106342321963506445128021735112969870361300946050473481516578275024190814652651978882596933140354769827463965033691904737280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8025212614108572676736839405281744429565781692059676667725610668691264741085523937602896318201275793160865922841318919618089697413209755098675409005767947822363 : Int) * 1087312265037 + (1 : Int) * 719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840) * (239760401304802088160354727116857547363106342321963506445128021735112969870361300946050473481516578275024190814652651978882596933140354769827463965033691904737280 : Int) = (-2675070871149016824886061509261706141666397793636152993975804693579911274734925489449965758710477850526054433877955361982424874905246012477326816723329020540681 : Int) * 719281203914406264481064181350572642089319026965890519335384065205338909611083902838151420444549734825072572443957955936647790799421064309482391895101075714211840 * 1087312265037 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) + ((q11EdgeS000G011082P06LogUp - q11EdgeS000G011082P06LogDown) / q11EdgeS000G011082P06LogDown)) = N3.frac (-2675070871149016824886061509261706141666397793636152993975804693579911274734925489449965758710477850526054433877955361982424874905246012477326816723329020540681) (239760401304802088160354727116857547363106342321963506445128021735112969870361300946050473481516578275024190814652651978882596933140354769827463965033691904737280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (239760401304802088160354727116857547363106342321963506445128021735112969870361300946050473481516578275024190814652651978882596933140354769827463965033691904737280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (22865333681564530197177384101567988144217142326542235035431673215400025355373506636242911670829446628096026498284592817199954694093738057120081326011056128000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2675070871149016824886061509261706141666397793636152993975804693579911274734925489449965758710477850526054433877955361982424874905246012477326816723329020540681 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 239760401304802088160354727116857547363106342321963506445128021735112969870361300946050473481516578275024190814652651978882596933140354769827463965033691904737280) * (22865333681564530197177384101567988144217142326542235035431673215400025355373506636242911670829446628096026498284592817199954694093738057120081326011056128000000000000000000000 : Int) = (15593926935500677407872816236082074675643439658070628586815509081345920385496238421600401122890164280196135710447833086380693382347805517392233154983971081599409963537540247879 : Int) * 239760401304802088160354727116857547363106342321963506445128021735112969870361300946050473481516578275024190814652651978882596933140354769827463965033691904737280 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) + ((q11EdgeS000G011082P06LogUp - q11EdgeS000G011082P06LogDown) / q11EdgeS000G011082P06LogDown)) + ((q11EdgeS000G011082P06LogK : Rat) * L2.hi)) = N3.frac (15593926935500677407872816236082074675643439658070628586815509081345920385496238421600401122890164280196135710447833086380693382347805517392233154983971081599409963537540247879) (22865333681564530197177384101567988144217142326542235035431673215400025355373506636242911670829446628096026498284592817199954694093738057120081326011056128000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (68596001044693590591532152304703964432651426979626705106295019646200076066120519908728735012488339884288079494853778451599864082281214171360243978033168384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749855839719 : Int) * 68596001044693590591532152304703964432651426979626705106295019646200076066120519908728735012488339884288079494853778451599864082281214171360243978033168384000000000000000000000 ≤ (46781780806438944550164360869501904293412842757712975316109930173298161328104009149895359114954259366601543785501949852046895566284661611172679480137948211547431437100896169003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13604282240080510737525100627972655484931406174100371251798806409016493416401449977356364327440992676380491101600829167878431117593094825214430488862095142561305128850925027328 rfl
  have hInt115 : (46781780806438944550164360869501904293412842757712975316109930173298161328104009149895359114954259366601543785501949852046895566284661611172679480137948211547431437100896169003 : Int) * 1099511627776 < ((749855839719 : Int)+1) * 68596001044693590591532152304703964432651426979626705106295019646200076066120519908728735012488339884288079494853778451599864082281214171360243978033168384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54991718804613079854007051676731308947720020805526333854496213237183582649719069931372370685047347207907588393252949283721432964688119346145813489171073241438694871149074972671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) + ((q11EdgeS000G011082P06LogK : Rat) * L2.lo))) = N3.frac (749855839719) 1099511627776 := root129_rdn_cert (749855839719 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (22865333681564530197177384101567988144217142326542235035431673215400025355373506636242911670829446628096026498284592817199954694093738057120081326011056128000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749855839721 : Int)-1) * 22865333681564530197177384101567988144217142326542235035431673215400025355373506636242911670829446628096026498284592817199954694093738057120081326011056128000000000000000000000 < (15593926935500677407872816236082074675643439658070628586815509081345920385496238421600401122890164280196135710447833086380693382347805517392233154983971081599409963537540247879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4791303909163928041681912798955837332787596525817650614344871430978295497928880815899811164636040872934680258633710959171113793908247305430560252386766410313685228553821487103 rfl
  have hInt119 : (15593926935500677407872816236082074675643439658070628586815509081345920385496238421600401122890164280196135710447833086380693382347805517392233154983971081599409963537540247879 : Int) * 1099511627776 ≤ (749855839721 : Int) * 22865333681564530197177384101567988144217142326542235035431673215400025355373506636242911670829446628096026498284592817199954694093738057120081326011056128000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18074029772400602155495471302612150811429545800724584421086801784421729857444625820343100506193405755161346239650881858028840900185490751689521073624289717686314771446178512896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) + ((q11EdgeS000G011082P06LogUp - q11EdgeS000G011082P06LogDown) / q11EdgeS000G011082P06LogDown)) + ((q11EdgeS000G011082P06LogK : Rat) * L2.hi))) = N3.frac (749855839721) 1099511627776 := root129_rup_cert (749855839721 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082P06LogPositive.lo = N3.frac (749855839719) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G011082P06LogPositive.hi = N3.frac (749855839721) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749855839719 : Int) * 1099511627776 = (749855839719 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) + ((q11EdgeS000G011082P06LogK : Rat) * L2.lo))) = q11EdgeS000G011082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749855839721 : Int) * 1099511627776 = (749855839721 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082P06LogY * q11EdgeS000G011082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P06LogY) * q11EdgeS000G011082P06LogP6) / ((1 : Rat) - (q11EdgeS000G011082P06LogY ^ 2))))) + ((q11EdgeS000G011082P06LogUp - q11EdgeS000G011082P06LogDown) / q11EdgeS000G011082P06LogDown)) + ((q11EdgeS000G011082P06LogK : Rat) * L2.hi))) = q11EdgeS000G011082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082P06LogValue : QI := ⟨((749855839719 : Rat) / 1099511627776), ((749855839721 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P06LogValue_exact : logI q11EdgeS000G011082P06LogArgument = q11EdgeS000G011082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P06LogArgument q11EdgeS000G011082P06LogK q11EdgeS000G011082P06LogPositive q11EdgeS000G011082P06LogValue q11EdgeS000G011082P06LogK_exact q11EdgeS000G011082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P06LogArgument = N3.frac (3090808219747023965742666708342836065895361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (3090808219747023965742666708342836065895361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3090808219747023965742666708342836065895360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P06LogPositive.lo = N3.frac (749855839719) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082P06LogPositive.hi = N3.frac (749855839721) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082P06LogValue.lo = N3.frac (749855839719) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082P06LogValue.hi = N3.frac (749855839721) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749855839719 : Int) * 1099511627776 = (749855839719 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082P06LogPositive.lo = q11EdgeS000G011082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749855839721 : Int) * 1099511627776 = (749855839721 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082P06LogPositive.hi = q11EdgeS000G011082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P06AtanMagnitude : Rat := ((585962712767563502923 : Rat) / 8416339675000000000)
def q11EdgeS000G011082P06AtanReduced : Rat := ((8416339675000000000 : Rat) / 585962712767563502923)
def q11EdgeS000G011082P06AtanRatio : Rat := ((8416339675000000000 : Rat) / 585962712767563502923)
def q11EdgeS000G011082P06AtanDown : Rat := ((15792580541 : Rat) / 1099511627776)
def q11EdgeS000G011082P06AtanUp : Rat := ((7896290271 : Rat) / 549755813888)
def q11EdgeS000G011082P06AtanIndex : Nat := 0
theorem q11EdgeS000G011082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P06AtanArgument = q11EdgeS000G011082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P06AtanArgument = N3.frac (585962712767563502923) (8416339675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (0 : Int) * 8416339675000000000 ≤ (585962712767563502923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585962712767563502923 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P06AtanMagnitude = N3.frac (585962712767563502923) (8416339675000000000) := rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585962712767563502923 : Int) * 8416339675000000000 = (585962712767563502923 : Int) * 8416339675000000000 := rfl
  have hBridge11 : q11EdgeS000G011082P06AtanArgument = q11EdgeS000G011082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P06AtanMagnitude = q11EdgeS000G011082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P06AtanMagnitude = N3.frac (585962712767563502923) (8416339675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (1 : Int) * 8416339675000000000 < (585962712767563502923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577546373092563502922 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8416339675000000000 * (585962712767563502923 : Int) = (8416339675000000000 : Int) * 1 * (585962712767563502923 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P06AtanMagnitude) = N3.frac (8416339675000000000) (585962712767563502923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P06AtanReduced = N3.frac (8416339675000000000) (585962712767563502923) := rfl
  have hInt14 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8416339675000000000 : Int) * 585962712767563502923 = (8416339675000000000 : Int) * 585962712767563502923 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P06AtanMagnitude) = q11EdgeS000G011082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P06AtanIndex_exact : atIdx q11EdgeS000G011082P06AtanReduced = q11EdgeS000G011082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P06AtanReduced = N3.frac (8416339675000000000) (585962712767563502923) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (585962712767563502923 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 585962712767563502922 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8416339675000000000 : Int) * 8 < (1 : Int) * 585962712767563502923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518631995367563502922 rfl
  have hBridge13 : q11EdgeS000G011082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P06AtanIndex]
theorem q11EdgeS000G011082P06AtanRatio_exact : (q11EdgeS000G011082P06AtanReduced - (q11EdgeS000G011082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P06AtanReduced * ((q11EdgeS000G011082P06AtanIndex : Rat) / 4)) = q11EdgeS000G011082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P06AtanReduced = N3.frac (8416339675000000000) (585962712767563502923) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8416339675000000000 : Int) * 1 - (0 : Int) * 585962712767563502923) * (585962712767563502923 : Int) = (8416339675000000000 : Int) * 585962712767563502923 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P06AtanReduced - ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (8416339675000000000) (585962712767563502923) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8416339675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 585962712767563502923 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P06AtanReduced * ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P06AtanReduced * ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8416339675000000000 : Int) * 1 * (585962712767563502923 : Int) = (8416339675000000000 : Int) * 585962712767563502923 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P06AtanReduced - ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P06AtanReduced * ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8416339675000000000) (585962712767563502923) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P06AtanRatio = N3.frac (8416339675000000000) (585962712767563502923) := rfl
  have hInt35 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (585962712767563502923 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8416339675000000000 : Int) * 585962712767563502923 = (8416339675000000000 : Int) * 585962712767563502923 := rfl
  have hBridge38 : ((q11EdgeS000G011082P06AtanReduced - ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P06AtanReduced * ((q11EdgeS000G011082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P06AtanDown_exact : rdn q11EdgeS000G011082P06AtanRatio = q11EdgeS000G011082P06AtanDown := by
  have hBridge1 : q11EdgeS000G011082P06AtanRatio = N3.frac (8416339675000000000) (585962712767563502923) := rfl
  have hInt2 : 0 < (585962712767563502923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (15792580541 : Int) * 585962712767563502923 ≤ (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 570385180556433578657 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 < ((15792580541 : Int)+1) * 585962712767563502923 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15577532211129924265 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P06AtanRatio) = N3.frac (15792580541) 1099511627776 := root129_rdn_cert (15792580541 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15792580541 : Int) * 1099511627776 = (15792580541 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P06AtanRatio) = q11EdgeS000G011082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P06AtanUp_exact : rup q11EdgeS000G011082P06AtanRatio = q11EdgeS000G011082P06AtanUp := by
  have hBridge1 : q11EdgeS000G011082P06AtanRatio = N3.frac (8416339675000000000) (585962712767563502923) := rfl
  have hInt2 : 0 < (585962712767563502923 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((15792580542 : Int)-1) * 585962712767563502923 < (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 570385180556433578656 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 ≤ (15792580542 : Int) * 585962712767563502923 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15577532211129924266 rfl
  have hBridge5 : (rup q11EdgeS000G011082P06AtanRatio) = N3.frac (15792580542) 1099511627776 := root129_rup_cert (15792580542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P06AtanUp = N3.frac (7896290271) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15792580542 : Int) * 549755813888 = (7896290271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P06AtanRatio) = q11EdgeS000G011082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P06AtanH0 : Rat := ((8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G011082P06AtanH1 : Rat := ((2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G011082P06AtanH2 : Rat := ((1224244614025127684378249248037796305875665837716240875978061495778524634493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G011082P06AtanH3 : Rat := ((144665449523601121259271857354842126655055005628655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G011082P06AtanH4 : Rat := ((13295939365359625175093807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P06AtanP1 : Rat := ((249405600143971852681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082P06AtanP2 : Rat := ((62203153383174772622760721564399566887761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082P06AtanP3 : Rat := ((15513814800378237306019296526321791211965159159784932353937241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082P06AtanP4 : Rat := ((3869232290810767161210499266225870604325753662510745263750403974454203011571593121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082P06AtanP5 : Rat := ((965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082P06AtanP6 : Rat := ((240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082P06AtanH6_exact : hsum (-q11EdgeS000G011082P06AtanDown ^ 2) 6 0 = q11EdgeS000G011082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge8 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (-249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P06AtanH5_exact : hsum (-q11EdgeS000G011082P06AtanDown ^ 2) 5 1 = q11EdgeS000G011082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge8 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (-249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-249405600143971852681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH6)) = q11EdgeS000G011082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P06AtanDown ^ 2) 5 0 q11EdgeS000G011082P06AtanH6 q11EdgeS000G011082P06AtanH5 q11EdgeS000G011082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec1786d1d0132092 : q11EdgeS000G011082P06AtanH4 = N3.frac (13295939365359625175093807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanH4_exact : hsum (-q11EdgeS000G011082P06AtanDown ^ 2) 4 2 = q11EdgeS000G011082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge8 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (-249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P06AtanH4 = N3.frac (13295939365359625175093807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec1786d1d0132092
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-249405600143971852681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-249405600143971852681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH5) = N3.frac (-249405600143971852681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-249405600143971852681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13295939365359625175093807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH5)) = N3.frac (13295939365359625175093807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13295939365359625175093807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13295939365359625175093807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH5)) = q11EdgeS000G011082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P06AtanDown ^ 2) 4 1 q11EdgeS000G011082P06AtanH5 q11EdgeS000G011082P06AtanH4 q11EdgeS000G011082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_82ca8a4be6ac5172 : q11EdgeS000G011082P06AtanH3 = N3.frac (144665449523601121259271857354842126655055005628655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanH3_exact : hsum (-q11EdgeS000G011082P06AtanDown ^ 2) 3 3 = q11EdgeS000G011082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge8 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (-249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P06AtanH3 = N3.frac (144665449523601121259271857354842126655055005628655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82ca8a4be6ac5172
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P06AtanH4 = N3.frac (13295939365359625175093807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec1786d1d0132092
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-249405600143971852681 : Int) * (13295939365359625175093807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-3316081736895377556134440581413184411759446567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH4) = N3.frac (-3316081736895377556134440581413184411759446567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-3316081736895377556134440581413184411759446567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144665449523601121259271857354842126655055005628655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH4)) = N3.frac (144665449523601121259271857354842126655055005628655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144665449523601121259271857354842126655055005628655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144665449523601121259271857354842126655055005628655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH4)) = q11EdgeS000G011082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P06AtanDown ^ 2) 3 2 q11EdgeS000G011082P06AtanH4 q11EdgeS000G011082P06AtanH3 q11EdgeS000G011082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7bff68ceae0191c3 : q11EdgeS000G011082P06AtanH2 = N3.frac (1224244614025127684378249248037796305875665837716240875978061495778524634493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanH2_exact : hsum (-q11EdgeS000G011082P06AtanDown ^ 2) 2 4 = q11EdgeS000G011082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge8 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (-249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P06AtanH2 = N3.frac (1224244614025127684378249248037796305875665837716240875978061495778524634493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bff68ceae0191c3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P06AtanH3 = N3.frac (144665449523601121259271857354842126655055005628655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_82ca8a4be6ac5172
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-249405600143971852681 : Int) * (144665449523601121259271857354842126655055005628655 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-36080373258531204595183995409245118556100563712612400042320343452174055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH3) = N3.frac (-36080373258531204595183995409245118556100563712612400042320343452174055) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-36080373258531204595183995409245118556100563712612400042320343452174055 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224244614025127684378249248037796305875665837716240875978061495778524634493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH3)) = N3.frac (1224244614025127684378249248037796305875665837716240875978061495778524634493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224244614025127684378249248037796305875665837716240875978061495778524634493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224244614025127684378249248037796305875665837716240875978061495778524634493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH3)) = q11EdgeS000G011082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P06AtanDown ^ 2) 2 3 q11EdgeS000G011082P06AtanH3 q11EdgeS000G011082P06AtanH2 q11EdgeS000G011082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e10a6a5387396966 : q11EdgeS000G011082P06AtanH1 = N3.frac (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanH1_exact : hsum (-q11EdgeS000G011082P06AtanDown ^ 2) 1 5 = q11EdgeS000G011082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge8 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (-249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P06AtanH1 = N3.frac (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e10a6a5387396966
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P06AtanH2 = N3.frac (1224244614025127684378249248037796305875665837716240875978061495778524634493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7bff68ceae0191c3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-249405600143971852681 : Int) * (1224244614025127684378249248037796305875665837716240875978061495778524634493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-305333462683962150414901270063935376163900601724539062108301099068964265038691612880755567125733 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH2) = N3.frac (-305333462683962150414901270063935376163900601724539062108301099068964265038691612880755567125733) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-305333462683962150414901270063935376163900601724539062108301099068964265038691612880755567125733 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH2)) = N3.frac (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH2)) = q11EdgeS000G011082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P06AtanDown ^ 2) 1 4 q11EdgeS000G011082P06AtanH2 q11EdgeS000G011082P06AtanH1 q11EdgeS000G011082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe208e9bd9aca7d4 : q11EdgeS000G011082P06AtanH0 = N3.frac (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanH0_exact : hsum (-q11EdgeS000G011082P06AtanDown ^ 2) 0 6 = q11EdgeS000G011082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge8 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (-249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P06AtanH0 = N3.frac (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe208e9bd9aca7d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P06AtanH1 = N3.frac (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e10a6a5387396966
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-249405600143971852681 : Int) * (2466759693025967183015835169355768756989959822720209410226724755935594819011601143663640454844619547 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-615223681650101123984137510294973506591002548720288444676025289679602498563174927802961543710268005072304598166176955507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH1) = N3.frac (-615223681650101123984137510294973506591002548720288444676025289679602498563174927802961543710268005072304598166176955507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-615223681650101123984137510294973506591002548720288444676025289679602498563174927802961543710268005072304598166176955507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH1)) = N3.frac (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P06AtanDown ^ 2)) * q11EdgeS000G011082P06AtanH1)) = q11EdgeS000G011082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P06AtanDown ^ 2) 0 5 q11EdgeS000G011082P06AtanH1 q11EdgeS000G011082P06AtanH0 q11EdgeS000G011082P06AtanH1_exact hBridge33
theorem q11EdgeS000G011082P06AtanP0_exact : (q11EdgeS000G011082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c37a401293c112a5 : q11EdgeS000G011082P06AtanP1 = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanP1_exact : (q11EdgeS000G011082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P06AtanP1 = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c37a401293c112a5
  have hBridge2 : q11EdgeS000G011082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge10 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (249405600143971852681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06AtanP0 * (q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (249405600143971852681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (249405600143971852681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P06AtanP0 * (q11EdgeS000G011082P06AtanDown ^ 2)) = q11EdgeS000G011082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06AtanDown ^ 2) 0 q11EdgeS000G011082P06AtanP0 q11EdgeS000G011082P06AtanP1 q11EdgeS000G011082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78c0f14e5c50a147 : q11EdgeS000G011082P06AtanP2 = N3.frac (62203153383174772622760721564399566887761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanP2_exact : (q11EdgeS000G011082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P06AtanP2 = N3.frac (62203153383174772622760721564399566887761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c0f14e5c50a147
  have hBridge2 : q11EdgeS000G011082P06AtanP1 = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c37a401293c112a5
  have hBridge3 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge10 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (249405600143971852681 : Int) * (249405600143971852681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (62203153383174772622760721564399566887761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06AtanP1 * (q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (62203153383174772622760721564399566887761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62203153383174772622760721564399566887761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (62203153383174772622760721564399566887761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P06AtanP1 * (q11EdgeS000G011082P06AtanDown ^ 2)) = q11EdgeS000G011082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06AtanDown ^ 2) 1 q11EdgeS000G011082P06AtanP1 q11EdgeS000G011082P06AtanP2 q11EdgeS000G011082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cbcfed3935d8ebc6 : q11EdgeS000G011082P06AtanP3 = N3.frac (15513814800378237306019296526321791211965159159784932353937241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanP3_exact : (q11EdgeS000G011082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P06AtanP3 = N3.frac (15513814800378237306019296526321791211965159159784932353937241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbcfed3935d8ebc6
  have hBridge2 : q11EdgeS000G011082P06AtanP2 = N3.frac (62203153383174772622760721564399566887761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_78c0f14e5c50a147
  have hBridge3 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge10 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (62203153383174772622760721564399566887761 : Int) * (249405600143971852681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (15513814800378237306019296526321791211965159159784932353937241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06AtanP2 * (q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (15513814800378237306019296526321791211965159159784932353937241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15513814800378237306019296526321791211965159159784932353937241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (15513814800378237306019296526321791211965159159784932353937241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P06AtanP2 * (q11EdgeS000G011082P06AtanDown ^ 2)) = q11EdgeS000G011082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06AtanDown ^ 2) 2 q11EdgeS000G011082P06AtanP2 q11EdgeS000G011082P06AtanP3 q11EdgeS000G011082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40634584478743d8 : q11EdgeS000G011082P06AtanP4 = N3.frac (3869232290810767161210499266225870604325753662510745263750403974454203011571593121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanP4_exact : (q11EdgeS000G011082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P06AtanP4 = N3.frac (3869232290810767161210499266225870604325753662510745263750403974454203011571593121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40634584478743d8
  have hBridge2 : q11EdgeS000G011082P06AtanP3 = N3.frac (15513814800378237306019296526321791211965159159784932353937241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cbcfed3935d8ebc6
  have hBridge3 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge10 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15513814800378237306019296526321791211965159159784932353937241 : Int) * (249405600143971852681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3869232290810767161210499266225870604325753662510745263750403974454203011571593121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06AtanP3 * (q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (3869232290810767161210499266225870604325753662510745263750403974454203011571593121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3869232290810767161210499266225870604325753662510745263750403974454203011571593121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3869232290810767161210499266225870604325753662510745263750403974454203011571593121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P06AtanP3 * (q11EdgeS000G011082P06AtanDown ^ 2)) = q11EdgeS000G011082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06AtanDown ^ 2) 3 q11EdgeS000G011082P06AtanP3 q11EdgeS000G011082P06AtanP4 q11EdgeS000G011082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e19844b0bee61389 : q11EdgeS000G011082P06AtanP5 = N3.frac (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanP5_exact : (q11EdgeS000G011082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P06AtanP5 = N3.frac (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e19844b0bee61389
  have hBridge2 : q11EdgeS000G011082P06AtanP4 = N3.frac (3869232290810767161210499266225870604325753662510745263750403974454203011571593121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40634584478743d8
  have hBridge3 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge10 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3869232290810767161210499266225870604325753662510745263750403974454203011571593121 : Int) * (249405600143971852681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06AtanP4 * (q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P06AtanP4 * (q11EdgeS000G011082P06AtanDown ^ 2)) = q11EdgeS000G011082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06AtanDown ^ 2) 4 q11EdgeS000G011082P06AtanP4 q11EdgeS000G011082P06AtanP5 q11EdgeS000G011082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_68fa38de68453d22 : q11EdgeS000G011082P06AtanP6 = N3.frac (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanP6_exact : (q11EdgeS000G011082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P06AtanP6 = N3.frac (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_68fa38de68453d22
  have hBridge2 : q11EdgeS000G011082P06AtanP5 = N3.frac (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e19844b0bee61389
  have hBridge3 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15792580541 : Int) * (15792580541 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (249405600143971852681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P06AtanDown ^ 2) = (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanDown) := pow_two q11EdgeS000G011082P06AtanDown
  have hBridge10 : (q11EdgeS000G011082P06AtanDown ^ 2) = N3.frac (249405600143971852681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (965008201586094411663177215575013571581756829167645776586120963183326825187177528662129543101085007401 : Int) * (249405600143971852681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P06AtanP5 * (q11EdgeS000G011082P06AtanDown ^ 2)) = N3.frac (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P06AtanP5 * (q11EdgeS000G011082P06AtanDown ^ 2)) = q11EdgeS000G011082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P06AtanDown ^ 2) 5 q11EdgeS000G011082P06AtanP5 q11EdgeS000G011082P06AtanP6 q11EdgeS000G011082P06AtanP5_exact hBridge19
def q11EdgeS000G011082P06AtanSeries : QI := ⟨((2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Rat) / (45045 * 2 ^ 520)), ((2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G011082P06AtanShifted : QI := ⟨((2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Rat) / (45045 * 2 ^ 520)), ((2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G011082P06AtanPositive : QI := ⟨((4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G011082P06AtanValue : QI := ⟨((1711317331523 : Rat) / 1099511627776), ((1711317331525 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_95b56129f7796429 : q11EdgeS000G011082P06AtanSeries.lo = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3eb8b39fb3694822 : q11EdgeS000G011082P06AtanSeries.hi = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanSeries_exact : atser q11EdgeS000G011082P06AtanRatio = q11EdgeS000G011082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P06AtanRatio q11EdgeS000G011082P06AtanDown q11EdgeS000G011082P06AtanUp q11EdgeS000G011082P06AtanH0 q11EdgeS000G011082P06AtanP6 q11EdgeS000G011082P06AtanSeries
    q11EdgeS000G011082P06AtanDown_exact q11EdgeS000G011082P06AtanUp_exact q11EdgeS000G011082P06AtanH0_exact q11EdgeS000G011082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P06AtanDown = N3.frac (15792580541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P06AtanUp = N3.frac (7896290271) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082P06AtanH0 = N3.frac (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fe208e9bd9aca7d4
  have hBridge7 : q11EdgeS000G011082P06AtanP6 = N3.frac (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_68fa38de68453d22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (15792580541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15792580541 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15792580541 : Int) * (8946880603889488162033775793480141171045839569604539183513558645123664407789791564463918187571967317920332186287403887592333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (141294332527635459662184462580871312127791478605944460574828254268642307065075351079398821465665039102076598673418441668598429476592153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanH0) = N3.frac (141294332527635459662184462580871312127791478605944460574828254268642307065075351079398821465665039102076598673418441668598429476592153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15792580541 : Int) * (240678449660434847032211646530943923101652643664998537853017432093564383252578878313819379381589736524938096176794566692081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3800933800745431422839217249198155154337359905285062831691015016214613770285343481726430822210390686689054338911232369695885139395821 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanP6) = N3.frac (3800933800745431422839217249198155154337359905285062831691015016214613770285343481726430822210390686689054338911232369695885139395821) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3800933800745431422839217249198155154337359905285062831691015016214613770285343481726430822210390686689054338911232369695885139395821 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3800933800745431422839217249198155154337359905285062831691015016214613770285343481726430822210390686689054338911232369695885139395821 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanP6) / (13 : Rat)) = N3.frac (3800933800745431422839217249198155154337359905285062831691015016214613770285343481726430822210390686689054338911232369695885139395821) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((141294332527635459662184462580871312127791478605944460574828254268642307065075351079398821465665039102076598673418441668598429476592153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3800933800745431422839217249198155154337359905285062831691015016214613770285343481726430822210390686689054338911232369695885139395821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanH0) - ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanP6) / (13 : Rat))) = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((141294332527635459662184462580871312127791478605944460574828254268642307065075351079398821465665039102076598673418441668598429476592153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3800933800745431422839217249198155154337359905285062831691015016214613770285343481726430822210390686689054338911232369695885139395821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2220586767852357543569702319106216041883443466713459982592349410298012201420293639202469891624702823117238166945974809958781772906813242887209261517344315599829 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanH0) + ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanP6) / (13 : Rat))) = N3.frac (2220586767852357543569702319106216041883443466713459982592349410298012201420293639202469891624702823117238166945974809958781772906813242887209261517344315599829) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7896290271 : Int) * 1099511627776 - (15792580541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082P06AtanUp - q11EdgeS000G011082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2220586767852357543569702319106216041883443466713459982592349410298012201420293639202469891624702823117238166945974809958781772906813242887209261517344315599829 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanH0) + ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P06AtanUp - q11EdgeS000G011082P06AtanDown)) = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P06AtanSeries.lo = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95b56129f7796429
  have hBridge52 : q11EdgeS000G011082P06AtanSeries.hi = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3eb8b39fb3694822
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanH0) - ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanP6) / (13 : Rat))) = q11EdgeS000G011082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanH0) + ((q11EdgeS000G011082P06AtanDown * q11EdgeS000G011082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P06AtanUp - q11EdgeS000G011082P06AtanDown)) = q11EdgeS000G011082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2cc2d1e351405be6 : q11EdgeS000G011082P06AtanShifted.lo = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb742692a7feeb68 : q11EdgeS000G011082P06AtanShifted.hi = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanShifted_exact : atanS q11EdgeS000G011082P06AtanReduced = q11EdgeS000G011082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P06AtanReduced q11EdgeS000G011082P06AtanRatio q11EdgeS000G011082P06AtanIndex q11EdgeS000G011082P06AtanSeries q11EdgeS000G011082P06AtanShifted
    q11EdgeS000G011082P06AtanIndex_exact q11EdgeS000G011082P06AtanRatio_exact q11EdgeS000G011082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P06AtanSeries.lo = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95b56129f7796429
  have hBridge5 : q11EdgeS000G011082P06AtanSeries.hi = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3eb8b39fb3694822
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P06AtanSeries.lo) = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P06AtanSeries.hi) = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P06AtanShifted.lo = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cc2d1e351405be6
  have hBridge17 : q11EdgeS000G011082P06AtanShifted.hi = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb742692a7feeb68
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P06AtanSeries.lo) = q11EdgeS000G011082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P06AtanSeries.hi) = q11EdgeS000G011082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ae4a2e0878990008 : q11EdgeS000G011082P06AtanPositive.lo = N3.frac (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c07f85de41899b89 : q11EdgeS000G011082P06AtanPositive.hi = N3.frac (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P06AtanPositive_exact : atanP q11EdgeS000G011082P06AtanMagnitude = q11EdgeS000G011082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P06AtanMagnitude q11EdgeS000G011082P06AtanReduced q11EdgeS000G011082P06AtanShifted q11EdgeS000G011082P06AtanPositive
    q11EdgeS000G011082P06AtanReduced_exact q11EdgeS000G011082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P06AtanMagnitude = N3.frac (585962712767563502923) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (1 : Int) * 8416339675000000000 < (585962712767563502923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577546373092563502922 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P06AtanShifted.lo = N3.frac (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cc2d1e351405be6
  have hBridge24 : q11EdgeS000G011082P06AtanShifted.hi = N3.frac (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb742692a7feeb68
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2220586767992976707018686189168800089099476642955905585928693035788462926666618509177606233983022011529733162786869214071145534235138696951682802328966156577749 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P06AtanShifted.hi) = N3.frac (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2220586767852357543569675978634976876043683190937923039377129852393868575934870020468407524351274745686909802780376891951323017760244588046887269033328302560299 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P06AtanShifted.lo) = N3.frac (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P06AtanPositive.lo = N3.frac (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae4a2e0878990008
  have hBridge46 : q11EdgeS000G011082P06AtanPositive.hi = N3.frac (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c07f85de41899b89
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P06AtanShifted.hi) = q11EdgeS000G011082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P06AtanShifted.lo) = q11EdgeS000G011082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P06AtanValue_exact : atanI q11EdgeS000G011082P06AtanArgument = q11EdgeS000G011082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P06AtanArgument q11EdgeS000G011082P06AtanMagnitude q11EdgeS000G011082P06AtanPositive q11EdgeS000G011082P06AtanValue
    q11EdgeS000G011082P06AtanMagnitude_exact q11EdgeS000G011082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P06AtanArgument = N3.frac (585962712767563502923) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (0 : Int) * 8416339675000000000 ≤ (585962712767563502923 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 585962712767563502923 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P06AtanPositive.lo = N3.frac (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae4a2e0878990008
  have hBridge10 : q11EdgeS000G011082P06AtanPositive.hi = N3.frac (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c07f85de41899b89
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1711317331523 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2460167334400531208722147777664469770407533496118167509537406853251385082611256883676182692019476553947243838590033914688489908084620501761300725017176848320112748749737951232 rfl
  have hInt13 : (4589920264332370063427251230815068825428636413193873074297117221335262281875556157907097047198687530197052063602225853904187384873655352016149704851789765932545460356341311807 : Int) * 1099511627776 < ((1711317331523 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 488830264253103001972734820207514305824439323162029559308090340266421854569714422818155334156930501229989975140484953283713918337567648840442945488091990079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P06AtanPositive.lo) = N3.frac (1711317331523) 1099511627776 := root129_rdn_cert (1711317331523 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1711317331525 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2460167350613369358457411853952375755336926238117849308028099757033338992829038405905998775892851466057344980867270340978813282107523281137271481155252119225878453218101428223 rfl
  have hInt17 : (4589920264335052161133513289779517401394216261593121882971573197175487164595496009763457114401677409958032194895341095397263772228343371712013446405463623517857225889043437249 : Int) * 1099511627776 ≤ (1711317331525 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 488830248040264852237470743919608320895046581162347760817397436484467944351932900588339250283555589119888832863248526993390544314664869464472189350016719174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G011082P06AtanPositive.hi) = N3.frac (1711317331525) 1099511627776 := root129_rup_cert (1711317331525 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P06AtanValue.lo = N3.frac (1711317331523) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G011082P06AtanValue.hi = N3.frac (1711317331525) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1711317331523 : Int) * 1099511627776 = (1711317331523 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P06AtanPositive.lo) = q11EdgeS000G011082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1711317331525 : Int) * 1099511627776 = (1711317331525 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P06AtanPositive.hi) = q11EdgeS000G011082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P06 : EV := ⟨⟨((-492172915919 : Rat) / 549755813888), ((-246086457959 : Rat) / 274877906944)⟩, ⟨((749855839719 : Rat) / 2199023255552), ((749855839721 : Rat) / 2199023255552)⟩, ⟨((1711317331523 : Rat) / 1099511627776), ((1711317331525 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G011082P06AtU_exact : edge q11EdgeS000G011082P06U q11EdgeS000G011082Y = q11EdgeS000G011082P06 := by
  refine q11Edge082_exact q11EdgeS000G011082P06U q11EdgeS000G011082Y q11EdgeS000G011082P06LogArgument q11EdgeS000G011082P06AtanArgument q11EdgeS000G011082P06LogValue q11EdgeS000G011082P06AtanValue q11EdgeS000G011082P06
    q11EdgeS000G011082P06LogArgument_exact q11EdgeS000G011082P06AtanArgument_exact q11EdgeS000G011082P06LogValue_exact q11EdgeS000G011082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P06U = N3.frac (1757888138302690508769) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (1757888138302690508769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1757888138302690508769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P06LogValue.lo = N3.frac (749855839719) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082P06LogValue.hi = N3.frac (749855839721) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749855839719 : Int) * (2199023255552 : Int) = (749855839719 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.lo) = N3.frac (749855839719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749855839721 : Int) * (2199023255552 : Int) = (749855839721 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.hi) = N3.frac (749855839721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P06AtanValue.lo = N3.frac (1711317331523) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G011082P06AtanValue.hi = N3.frac (1711317331525) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749855839719 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449167415833 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449167415833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1757888138302690508769 : Int) * (-1449167415833 : Int) * (2748992933527801330034865602560000 : Int) = (-2547474210707593311343947755939577 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2547474210707593311343947755939577) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (1711317331523 : Int) * (4295301458637189578179477504 : Int) = (135028387066988935078359375 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.lo) = N3.frac (135028387066988935078359375) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2547474210707593311343947755939577 : Int) * 4295301458637189578179477504 + (135028387066988935078359375 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-2461056042984720392893797755939577 : Int) * 2748992933527801330034865602560000 * 4295301458637189578179477504 := rfl
  have hBridge57 : ((q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.lo)) = N3.frac (-2461056042984720392893797755939577) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749855839721 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449167415831 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449167415831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1757888138302690508769 : Int) * (-1449167415831 : Int) * (2748992933527801330034865602560000 : Int) = (-2547474210704077535067342374922039 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2547474210704077535067342374922039) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (1711317331525 : Int) * (4295301458637189578179477504 : Int) = (135028387067146741447265625 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.hi) = N3.frac (135028387067146741447265625) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2547474210704077535067342374922039 : Int) * 4295301458637189578179477504 + (135028387067146741447265625 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-2461056042981103620541092374922039 : Int) * 2748992933527801330034865602560000 * 4295301458637189578179477504 := rfl
  have hBridge77 : ((q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.hi)) = N3.frac (-2461056042981103620541092374922039) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-984345831838 : Int) * 2748992933527801330034865602560000 ≤ (-2461056042984720392893797755939577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116095425490721366796022734389248 rfl
  have hInt80 : (-2461056042984720392893797755939577 : Int) * 1099511627776 < ((-984345831838 : Int)+1) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2632897508037079963238842868170751 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.lo))) = N3.frac (-984345831838) 1099511627776 := root129_rdn_cert (-984345831838 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-984345831836 : Int)-1) * 2748992933527801330034865602560000 < (-2461056042981103620541092374922039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1343785748781246716708654715764735 rfl
  have hInt84 : (-2461056042981103620541092374922039 : Int) * 1099511627776 ≤ (-984345831836 : Int) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1405207184746554613326210886795264 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.hi))) = N3.frac (-984345831836) 1099511627776 := root129_rup_cert (-984345831836 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P06.g.lo = N3.frac (-492172915919) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-984345831838 : Int) * 549755813888 = (-492172915919 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.lo))) = q11EdgeS000G011082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P06.g.hi = N3.frac (-246086457959) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-984345831836 : Int) * 274877906944 = (-246086457959 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P06AtanValue.hi))) = q11EdgeS000G011082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P06.l.lo = N3.frac (749855839719) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749855839719 : Int) * 2199023255552 = (749855839719 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.lo) = q11EdgeS000G011082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P06.l.hi = N3.frac (749855839721) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749855839721 : Int) * 2199023255552 = (749855839721 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P06LogValue.hi) = q11EdgeS000G011082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P06.a.lo = N3.frac (1711317331523) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1711317331523 : Int) * 1099511627776 = (1711317331523 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G011082P06AtanValue.lo = q11EdgeS000G011082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P06.a.hi = N3.frac (1711317331525) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1711317331525 : Int) * 1099511627776 = (1711317331525 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G011082P06AtanValue.hi = q11EdgeS000G011082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P06_exact : edge (q11EdgeS000G011082X - pinnedEdge 6) q11EdgeS000G011082Y = q11EdgeS000G011082P06 := by
  rw [q11EdgeS000G011082P06U_exact]
  exact q11EdgeS000G011082P06AtU_exact

end Li2Lean.P0.Q11Data
end
