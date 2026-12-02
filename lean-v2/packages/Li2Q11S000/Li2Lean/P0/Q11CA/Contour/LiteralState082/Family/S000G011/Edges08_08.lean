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
def q11EdgeS000G011082P08U : Rat := ((1445363824770846157519 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082P08LogArgument : Rat := ((2089714098917934088439565183873806960235361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082P08AtanArgument : Rat := ((24497691945268578941 : Rat) / 427949475000000000)
theorem q11EdgeS000G011082P08U_exact : q11EdgeS000G011082X - pinnedEdge 8 = q11EdgeS000G011082P08U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (40 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (1445363824770846157519 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 8) = N3.frac (1445363824770846157519) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P08U = N3.frac (1445363824770846157519) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1445363824770846157519 : Int) * 1250097254127377405000 = (1445363824770846157519 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 8) = q11EdgeS000G011082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P08LogArgument_exact : q11EdgeS000G011082P08U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P08LogArgument := by
  have hBridge1 : q11EdgeS000G011082P08U = N3.frac (1445363824770846157519) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1445363824770846157519 : Int) * (1445363824770846157519 : Int) * (1562743144776808804440516743304534025000000 : Int) = (2089076585956209276488940183873806960235361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082P08U * q11EdgeS000G011082P08U) = N3.frac (2089076585956209276488940183873806960235361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08U ^ 2) = (q11EdgeS000G011082P08U * q11EdgeS000G011082P08U) := pow_two q11EdgeS000G011082P08U
  have hBridge8 : (q11EdgeS000G011082P08U ^ 2) = N3.frac (2089076585956209276488940183873806960235361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2089076585956209276488940183873806960235361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (2089714098917934088439565183873806960235361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P08U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (2089714098917934088439565183873806960235361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P08LogArgument = N3.frac (2089714098917934088439565183873806960235361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2089714098917934088439565183873806960235361 : Int) * 1562743144776808804440516743304534025000000 = (2089714098917934088439565183873806960235361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082P08U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P08AtanArgument_exact : q11EdgeS000G011082P08U / q11EdgeS000G011082Y = q11EdgeS000G011082P08AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P08U = N3.frac (1445363824770846157519) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (427949475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1445363824770846157519 : Int) * 250019450825475481 * (427949475000000000 : Int) = (24497691945268578941 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P08U / q11EdgeS000G011082Y) = N3.frac (24497691945268578941) (427949475000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P08AtanArgument = N3.frac (24497691945268578941) (427949475000000000) := rfl
  have hInt10 : (427949475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (427949475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24497691945268578941 : Int) * 427949475000000000 = (24497691945268578941 : Int) * 427949475000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P08U / q11EdgeS000G011082Y) = q11EdgeS000G011082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P08LogK : Int := 1
def q11EdgeS000G011082P08LogDown : Rat := ((367569193659 : Rat) / 549755813888)
def q11EdgeS000G011082P08LogUp : Rat := ((735138387319 : Rat) / 1099511627776)
def q11EdgeS000G011082P08LogY : Rat := ((-182186620229 : Rat) / 917325007547)
theorem q11EdgeS000G011082P08LogK_exact : logRed q11EdgeS000G011082P08LogArgument = q11EdgeS000G011082P08LogK := by
  have hBridge1 : q11EdgeS000G011082P08LogArgument = N3.frac (2089714098917934088439565183873806960235361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-558596893025725513670635214426063211001759 : Int) * 2089714098917934088439565183873806960235361 + (746960757351027559215275716145169157235249 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P08LogArgument.num = (2089714098917934088439565183873806960235361 : Int) ∧ q11EdgeS000G011082P08LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (-558596893025725513670635214426063211001759) (746960757351027559215275716145169157235249) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2089714098917934088439565183873806960235361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2089714098917934088439565183873806960235361 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2089714098917934088439565183873806960235361 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562743144776808804440516743304534025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562743144776808804440516743304534025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562743144776808804440516743304534025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2089714098917934088439565183873806960235361 : Int) * 1 * (1562743144776808804440516743304534025000000 : Int) = (2089714098917934088439565183873806960235361 : Int) * 1562743144776808804440516743304534025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P08LogArgument / pow2z (0 : Int)) = N3.frac (2089714098917934088439565183873806960235361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt41 : (4 : Int) * 1562743144776808804440516743304534025000000 < (2089714098917934088439565183873806960235361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18169717646567047556628578403284780706082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G011082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2089714098917934088439565183873806960235361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G011082P08LogArgument (0) he hBridge42
theorem q11EdgeS000G011082P08LogDown_exact : rdn (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK) = q11EdgeS000G011082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogArgument = N3.frac (2089714098917934088439565183873806960235361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125486289553617608881033486609068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089714098917934088439565183873806960235361 : Int) * 1 * (3125486289553617608881033486609068050000000 : Int) = (2089714098917934088439565183873806960235361 : Int) * 1562743144776808804440516743304534025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK) = N3.frac (2089714098917934088439565183873806960235361) (3125486289553617608881033486609068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125486289553617608881033486609068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (735138387318 : Int) * 3125486289553617608881033486609068050000000 ≤ (2089714098917934088439565183873806960235361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 748750733614827259801201626461287284987136 rfl
  have hInt18 : (2089714098917934088439565183873806960235361 : Int) * 1099511627776 < ((735138387318 : Int)+1) * 3125486289553617608881033486609068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2376735555938790349079831860147780765012863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK)) = N3.frac (735138387318) 1099511627776 := root129_rdn_cert (735138387318 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P08LogDown = N3.frac (367569193659) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735138387318 : Int) * 549755813888 = (367569193659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK)) = q11EdgeS000G011082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P08LogUp_exact : rup (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK) = q11EdgeS000G011082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G011082P08LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogArgument = N3.frac (2089714098917934088439565183873806960235361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3125486289553617608881033486609068050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2089714098917934088439565183873806960235361 : Int) * 1 * (3125486289553617608881033486609068050000000 : Int) = (2089714098917934088439565183873806960235361 : Int) * 1562743144776808804440516743304534025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK) = N3.frac (2089714098917934088439565183873806960235361) (3125486289553617608881033486609068050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3125486289553617608881033486609068050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((735138387319 : Int)-1) * 3125486289553617608881033486609068050000000 < (2089714098917934088439565183873806960235361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 748750733614827259801201626461287284987135 rfl
  have hInt18 : (2089714098917934088439565183873806960235361 : Int) * 1099511627776 ≤ (735138387319 : Int) * 3125486289553617608881033486609068050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2376735555938790349079831860147780765012864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK)) = N3.frac (735138387319) 1099511627776 := root129_rup_cert (735138387319 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P08LogUp = N3.frac (735138387319) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (735138387319 : Int) * 1099511627776 = (735138387319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P08LogArgument / pow2z q11EdgeS000G011082P08LogK)) = q11EdgeS000G011082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P08LogY_exact : logCoordinate q11EdgeS000G011082P08LogDown = q11EdgeS000G011082P08LogY := by
  have hBridge1 : q11EdgeS000G011082P08LogDown = N3.frac (367569193659) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367569193659 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182186620229 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P08LogDown - (1 : Rat)) = N3.frac (-182186620229) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367569193659 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917325007547 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P08LogDown + (1 : Rat)) = N3.frac (917325007547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182186620229 : Int) * 549755813888 * (917325007547 : Int) = (-182186620229 : Int) * 549755813888 * (917325007547 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P08LogDown - (1 : Rat)) / (q11EdgeS000G011082P08LogDown + (1 : Rat))) = N3.frac (-182186620229) (917325007547) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P08LogDown = ((q11EdgeS000G011082P08LogDown - (1 : Rat)) / (q11EdgeS000G011082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P08LogDown = N3.frac (-182186620229) (917325007547) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt23 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182186620229 : Int) * 917325007547 = (-182186620229 : Int) * 917325007547 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P08LogDown = q11EdgeS000G011082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P08LogH0 : Rat := ((1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172 : Rat) / 1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785)
def q11EdgeS000G011082P08LogH1 : Rat := ((593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307 : Rat) / 1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865)
def q11EdgeS000G011082P08LogH2 : Rat := ((424928879418386930745170747845702715102982325472276680495014442995582808672 : Rat) / 2064631921671538425200401576164571896038281296368283364340418133026041339985)
def q11EdgeS000G011082P08LogH3 : Rat := ((72321691301917494879688453352134689238861456004735 : Rat) / 490711422274789686794022130993030980854537049288933)
def q11EdgeS000G011082P08LogH4 : Rat := ((9555064545496332524641268 : Rat) / 83307031777639257088763691)
def q11EdgeS000G011082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P08LogP1 : Rat := ((33191964590465872012441 : Rat) / 841485169471103606957209)
def q11EdgeS000G011082P08LogP2 : Rat := ((1101706513374740282781044459660355827258778481 : Rat) / 708097290439811957855731790754734460107557069681)
def q11EdgeS000G011082P08LogP3 : Rat := ((36567803581019995097020262166177128647763395520597176285426895082121 : Rat) / 595853368447774437287273182154277603474251456383342962291606964798280329)
def q11EdgeS000G011082P08LogP4 : Rat := ((1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361 : Rat) / 501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761)
def q11EdgeS000G011082P08LogP5 : Rat := ((40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201 : Rat) / 421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049)
def q11EdgeS000G011082P08LogP6 : Rat := ((1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641 : Rat) / 355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241)
theorem q11EdgeS000G011082P08LogH6_exact : hsum (q11EdgeS000G011082P08LogY ^ 2) 6 0 = q11EdgeS000G011082P08LogH6 := by
  have hBridge1 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt2 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge6 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge8 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P08LogH5_exact : hsum (q11EdgeS000G011082P08LogY ^ 2) 5 1 = q11EdgeS000G011082P08LogH5 := by
  have hBridge1 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt2 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge6 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge8 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33191964590465872012441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841485169471103606957209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH6)) = q11EdgeS000G011082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 5 0 q11EdgeS000G011082P08LogH6 q11EdgeS000G011082P08LogH5 q11EdgeS000G011082P08LogH6_exact hBridge32
theorem q11EdgeS000G011082P08LogH4_exact : hsum (q11EdgeS000G011082P08LogY ^ 2) 4 2 = q11EdgeS000G011082P08LogH4 := by
  have hBridge1 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt2 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge6 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge8 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogH4 = N3.frac (9555064545496332524641268) (83307031777639257088763691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9256336864182139676529299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33191964590465872012441 : Int) * (1 : Int) * (9256336864182139676529299 : Int) = (33191964590465872012441 : Int) * 841485169471103606957209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH5) = N3.frac (33191964590465872012441) (9256336864182139676529299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9256336864182139676529299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83307031777639257088763691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9256336864182139676529299 + (33191964590465872012441 : Int) * 9) * (83307031777639257088763691 : Int) = (9555064545496332524641268 : Int) * 9 * 9256336864182139676529299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH5)) = N3.frac (9555064545496332524641268) (83307031777639257088763691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83307031777639257088763691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83307031777639257088763691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9555064545496332524641268 : Int) * 83307031777639257088763691 = (9555064545496332524641268 : Int) * 83307031777639257088763691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH5)) = q11EdgeS000G011082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 4 1 q11EdgeS000G011082P08LogH5 q11EdgeS000G011082P08LogH4 q11EdgeS000G011082P08LogH5_exact hBridge32
theorem q11EdgeS000G011082P08LogH3_exact : hsum (q11EdgeS000G011082P08LogY ^ 2) 3 3 = q11EdgeS000G011082P08LogH3 := by
  have hBridge1 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt2 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge6 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge8 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogH3 = N3.frac (72321691301917494879688453352134689238861456004735) (490711422274789686794022130993030980854537049288933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P08LogH4 = N3.frac (9555064545496332524641268) (83307031777639257088763691) := rfl
  have hInt19 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83307031777639257088763691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70101631753541383827717447284718711550648149898419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33191964590465872012441 : Int) * (9555064545496332524641268 : Int) * (70101631753541383827717447284718711550648149898419 : Int) = (317151364053730150281572295345139669744758015188 : Int) * 841485169471103606957209 * 83307031777639257088763691 := rfl
  have hBridge23 : ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH4) = N3.frac (317151364053730150281572295345139669744758015188) (70101631753541383827717447284718711550648149898419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70101631753541383827717447284718711550648149898419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490711422274789686794022130993030980854537049288933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70101631753541383827717447284718711550648149898419 + (317151364053730150281572295345139669744758015188 : Int) * 7) * (490711422274789686794022130993030980854537049288933 : Int) = (72321691301917494879688453352134689238861456004735 : Int) * 7 * 70101631753541383827717447284718711550648149898419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH4)) = N3.frac (72321691301917494879688453352134689238861456004735) (490711422274789686794022130993030980854537049288933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490711422274789686794022130993030980854537049288933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490711422274789686794022130993030980854537049288933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72321691301917494879688453352134689238861456004735 : Int) * 490711422274789686794022130993030980854537049288933 = (72321691301917494879688453352134689238861456004735 : Int) * 490711422274789686794022130993030980854537049288933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH4)) = q11EdgeS000G011082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 3 2 q11EdgeS000G011082P08LogH4 q11EdgeS000G011082P08LogH3 q11EdgeS000G011082P08LogH4_exact hBridge32
theorem q11EdgeS000G011082P08LogH2_exact : hsum (q11EdgeS000G011082P08LogY ^ 2) 2 4 = q11EdgeS000G011082P08LogH2 := by
  have hBridge1 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt2 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge6 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge8 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogH2 = N3.frac (424928879418386930745170747845702715102982325472276680495014442995582808672) (2064631921671538425200401576164571896038281296368283364340418133026041339985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P08LogH3 = N3.frac (72321691301917494879688453352134689238861456004735) (490711422274789686794022130993030980854537049288933) := rfl
  have hInt19 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490711422274789686794022130993030980854537049288933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (412926384334307685040080315232914379207656259273656672868083626605208267997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33191964590465872012441 : Int) * (72321691301917494879688453352134689238861456004735 : Int) * (412926384334307685040080315232914379207656259273656672868083626605208267997 : Int) = (2400499016815849141018086522557667179065213239724001525386163278074908135 : Int) * 841485169471103606957209 * 490711422274789686794022130993030980854537049288933 := rfl
  have hBridge23 : ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH3) = N3.frac (2400499016815849141018086522557667179065213239724001525386163278074908135) (412926384334307685040080315232914379207656259273656672868083626605208267997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (412926384334307685040080315232914379207656259273656672868083626605208267997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2064631921671538425200401576164571896038281296368283364340418133026041339985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 412926384334307685040080315232914379207656259273656672868083626605208267997 + (2400499016815849141018086522557667179065213239724001525386163278074908135 : Int) * 5) * (2064631921671538425200401576164571896038281296368283364340418133026041339985 : Int) = (424928879418386930745170747845702715102982325472276680495014442995582808672 : Int) * 5 * 412926384334307685040080315232914379207656259273656672868083626605208267997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH3)) = N3.frac (424928879418386930745170747845702715102982325472276680495014442995582808672) (2064631921671538425200401576164571896038281296368283364340418133026041339985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2064631921671538425200401576164571896038281296368283364340418133026041339985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2064631921671538425200401576164571896038281296368283364340418133026041339985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424928879418386930745170747845702715102982325472276680495014442995582808672 : Int) * 2064631921671538425200401576164571896038281296368283364340418133026041339985 = (424928879418386930745170747845702715102982325472276680495014442995582808672 : Int) * 2064631921671538425200401576164571896038281296368283364340418133026041339985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH3)) = q11EdgeS000G011082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 2 3 q11EdgeS000G011082P08LogH3 q11EdgeS000G011082P08LogH2 q11EdgeS000G011082P08LogH3_exact hBridge32
theorem q11EdgeS000G011082P08LogH1_exact : hsum (q11EdgeS000G011082P08LogY ^ 2) 1 5 = q11EdgeS000G011082P08LogH1 := by
  have hBridge1 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt2 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge6 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge8 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogH1 = N3.frac (593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307) (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P08LogH2 = N3.frac (424928879418386930745170747845702715102982325472276680495014442995582808672) (2064631921671538425200401576164571896038281296368283364340418133026041339985) := rfl
  have hInt19 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2064631921671538425200401576164571896038281296368283364340418133026041339985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33191964590465872012441 : Int) * (424928879418386930745170747845702715102982325472276680495014442995582808672 : Int) * (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) = (14104224319121441272411432721042649295406090039710506666201886656344125662479481764029687706688352 : Int) * 841485169471103606957209 * 2064631921671538425200401576164571896038281296368283364340418133026041339985 := rfl
  have hBridge23 : ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH2) = N3.frac (14104224319121441272411432721042649295406090039710506666201886656344125662479481764029687706688352) (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 + (14104224319121441272411432721042649295406090039710506666201886656344125662479481764029687706688352 : Int) * 3) * (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) = (593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307 : Int) * 3 * 1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH2)) = N3.frac (593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307) (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307 : Int) * 1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 = (593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307 : Int) * 1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH2)) = q11EdgeS000G011082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 1 4 q11EdgeS000G011082P08LogH2 q11EdgeS000G011082P08LogH1 q11EdgeS000G011082P08LogH2_exact hBridge32
theorem q11EdgeS000G011082P08LogH0_exact : hsum (q11EdgeS000G011082P08LogY ^ 2) 0 6 = q11EdgeS000G011082P08LogH0 := by
  have hBridge1 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt2 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge6 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge8 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P08LogH0 = N3.frac (1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172) (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P08LogH1 = N3.frac (593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307) (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865) := rfl
  have hInt19 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33191964590465872012441 : Int) * (593223271820196381125147878046867060421168833083980221958950394851695400092995231874939518011922307 : Int) * (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) = (19690245832496269248621761979827847899756241196088695888828083425846250101094231345213898137464387914666481942593029421387 : Int) * 841485169471103606957209 * 1737357142503224819558209335977473233377288229132809145878245524586053823291547250332729490915701865 := rfl
  have hBridge23 : ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH1) = N3.frac (19690245832496269248621761979827847899756241196088695888828083425846250101094231345213898137464387914666481942593029421387) (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 + (19690245832496269248621761979827847899756241196088695888828083425846250101094231345213898137464387914666481942593029421387 : Int) * 1) * (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) = (1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172 : Int) * 1 * 1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH1)) = N3.frac (1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172) (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172 : Int) * 1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 = (1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172 : Int) * 1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P08LogY ^ 2) * q11EdgeS000G011082P08LogH1)) = q11EdgeS000G011082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 0 5 q11EdgeS000G011082P08LogH1 q11EdgeS000G011082P08LogH0 q11EdgeS000G011082P08LogH1_exact hBridge32
theorem q11EdgeS000G011082P08LogP0_exact : (q11EdgeS000G011082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P08LogP0 := by
  have hBridge1 : q11EdgeS000G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P08LogP1_exact : (q11EdgeS000G011082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P08LogP1 := by
  have hBridge1 : q11EdgeS000G011082P08LogP1 = N3.frac (33191964590465872012441) (841485169471103606957209) := rfl
  have hBridge2 : q11EdgeS000G011082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt4 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge8 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge10 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33191964590465872012441 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 1 * 841485169471103606957209 := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogP0 * (q11EdgeS000G011082P08LogY ^ 2)) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33191964590465872012441 : Int) * 841485169471103606957209 = (33191964590465872012441 : Int) * 841485169471103606957209 := rfl
  have hBridge19 : (q11EdgeS000G011082P08LogP0 * (q11EdgeS000G011082P08LogY ^ 2)) = q11EdgeS000G011082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 0 q11EdgeS000G011082P08LogP0 q11EdgeS000G011082P08LogP1 q11EdgeS000G011082P08LogP0_exact hBridge19
theorem q11EdgeS000G011082P08LogP2_exact : (q11EdgeS000G011082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P08LogP2 := by
  have hBridge1 : q11EdgeS000G011082P08LogP2 = N3.frac (1101706513374740282781044459660355827258778481) (708097290439811957855731790754734460107557069681) := rfl
  have hBridge2 : q11EdgeS000G011082P08LogP1 = N3.frac (33191964590465872012441) (841485169471103606957209) := rfl
  have hBridge3 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt4 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge8 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge10 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge9.trans hBridge8
  have hInt11 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (708097290439811957855731790754734460107557069681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33191964590465872012441 : Int) * (33191964590465872012441 : Int) * (708097290439811957855731790754734460107557069681 : Int) = (1101706513374740282781044459660355827258778481 : Int) * 841485169471103606957209 * 841485169471103606957209 := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogP1 * (q11EdgeS000G011082P08LogY ^ 2)) = N3.frac (1101706513374740282781044459660355827258778481) (708097290439811957855731790754734460107557069681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (708097290439811957855731790754734460107557069681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (708097290439811957855731790754734460107557069681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1101706513374740282781044459660355827258778481 : Int) * 708097290439811957855731790754734460107557069681 = (1101706513374740282781044459660355827258778481 : Int) * 708097290439811957855731790754734460107557069681 := rfl
  have hBridge19 : (q11EdgeS000G011082P08LogP1 * (q11EdgeS000G011082P08LogY ^ 2)) = q11EdgeS000G011082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 1 q11EdgeS000G011082P08LogP1 q11EdgeS000G011082P08LogP2 q11EdgeS000G011082P08LogP1_exact hBridge19
theorem q11EdgeS000G011082P08LogP3_exact : (q11EdgeS000G011082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P08LogP3 := by
  have hBridge1 : q11EdgeS000G011082P08LogP3 = N3.frac (36567803581019995097020262166177128647763395520597176285426895082121) (595853368447774437287273182154277603474251456383342962291606964798280329) := rfl
  have hBridge2 : q11EdgeS000G011082P08LogP2 = N3.frac (1101706513374740282781044459660355827258778481) (708097290439811957855731790754734460107557069681) := rfl
  have hBridge3 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt4 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge8 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge10 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge9.trans hBridge8
  have hInt11 : (708097290439811957855731790754734460107557069681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (595853368447774437287273182154277603474251456383342962291606964798280329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1101706513374740282781044459660355827258778481 : Int) * (33191964590465872012441 : Int) * (595853368447774437287273182154277603474251456383342962291606964798280329 : Int) = (36567803581019995097020262166177128647763395520597176285426895082121 : Int) * 708097290439811957855731790754734460107557069681 * 841485169471103606957209 := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogP2 * (q11EdgeS000G011082P08LogY ^ 2)) = N3.frac (36567803581019995097020262166177128647763395520597176285426895082121) (595853368447774437287273182154277603474251456383342962291606964798280329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (595853368447774437287273182154277603474251456383342962291606964798280329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (595853368447774437287273182154277603474251456383342962291606964798280329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36567803581019995097020262166177128647763395520597176285426895082121 : Int) * 595853368447774437287273182154277603474251456383342962291606964798280329 = (36567803581019995097020262166177128647763395520597176285426895082121 : Int) * 595853368447774437287273182154277603474251456383342962291606964798280329 := rfl
  have hBridge19 : (q11EdgeS000G011082P08LogP2 * (q11EdgeS000G011082P08LogY ^ 2)) = q11EdgeS000G011082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 2 q11EdgeS000G011082P08LogP2 q11EdgeS000G011082P08LogP3 q11EdgeS000G011082P08LogP2_exact hBridge19
theorem q11EdgeS000G011082P08LogP4_exact : (q11EdgeS000G011082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P08LogP4 := by
  have hBridge1 : q11EdgeS000G011082P08LogP4 = N3.frac (1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361) (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761) := rfl
  have hBridge2 : q11EdgeS000G011082P08LogP3 = N3.frac (36567803581019995097020262166177128647763395520597176285426895082121) (595853368447774437287273182154277603474251456383342962291606964798280329) := rfl
  have hBridge3 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt4 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge8 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge10 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge9.trans hBridge8
  have hInt11 : (595853368447774437287273182154277603474251456383342962291606964798280329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36567803581019995097020262166177128647763395520597176285426895082121 : Int) * (33191964590465872012441 : Int) * (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 : Int) = (1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361 : Int) * 595853368447774437287273182154277603474251456383342962291606964798280329 * 841485169471103606957209 := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogP3 * (q11EdgeS000G011082P08LogY ^ 2)) = N3.frac (1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361) (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361 : Int) * 501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 = (1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361 : Int) * 501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 := rfl
  have hBridge19 : (q11EdgeS000G011082P08LogP3 * (q11EdgeS000G011082P08LogY ^ 2)) = q11EdgeS000G011082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 3 q11EdgeS000G011082P08LogP3 q11EdgeS000G011082P08LogP4 q11EdgeS000G011082P08LogP3_exact hBridge19
theorem q11EdgeS000G011082P08LogP5_exact : (q11EdgeS000G011082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P08LogP5 := by
  have hBridge1 : q11EdgeS000G011082P08LogP5 = N3.frac (40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201) (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049) := rfl
  have hBridge2 : q11EdgeS000G011082P08LogP4 = N3.frac (1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361) (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761) := rfl
  have hBridge3 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt4 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge8 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge10 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge9.trans hBridge8
  have hInt11 : (501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1213757241612326789587107147839576732322347559704626577024673285981599242728083876228667361 : Int) * (33191964590465872012441 : Int) * (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 : Int) = (40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201 : Int) * 501401772728203411127910342273441048593733976661705381205842864238399371801312337758363489441761 * 841485169471103606957209 := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogP4 * (q11EdgeS000G011082P08LogY ^ 2)) = N3.frac (40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201) (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201 : Int) * 421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 = (40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201 : Int) * 421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 := rfl
  have hBridge19 : (q11EdgeS000G011082P08LogP4 * (q11EdgeS000G011082P08LogY ^ 2)) = q11EdgeS000G011082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 4 q11EdgeS000G011082P08LogP4 q11EdgeS000G011082P08LogP5 q11EdgeS000G011082P08LogP4_exact hBridge19
theorem q11EdgeS000G011082P08LogP6_exact : (q11EdgeS000G011082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P08LogP6 := by
  have hBridge1 : q11EdgeS000G011082P08LogP6 = N3.frac (1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641) (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241) := rfl
  have hBridge2 : q11EdgeS000G011082P08LogP5 = N3.frac (40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201) (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049) := rfl
  have hBridge3 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hInt4 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge8 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge10 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge9.trans hBridge8
  have hInt11 : (421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40286987385017880836248412920644608270262787985101527032932903047597083294052154971637163859567240214964642638201 : Int) * (33191964590465872012441 : Int) * (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 : Int) = (1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641 : Int) * 421922155697304022146341489340064333439483694530364746625616859663145099520463176918888564209147348790710891455224605049 * 841485169471103606957209 := rfl
  have hBridge15 : (q11EdgeS000G011082P08LogP5 * (q11EdgeS000G011082P08LogY ^ 2)) = N3.frac (1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641) (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641 : Int) * 355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 = (1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641 : Int) * 355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 := rfl
  have hBridge19 : (q11EdgeS000G011082P08LogP5 * (q11EdgeS000G011082P08LogY ^ 2)) = q11EdgeS000G011082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08LogY ^ 2) 5 q11EdgeS000G011082P08LogP5 q11EdgeS000G011082P08LogP6 q11EdgeS000G011082P08LogP5_exact hBridge19
def q11EdgeS000G011082P08LogPositive : QI := ⟨((319501099521 : Rat) / 1099511627776), ((319501102949 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P08LogPositive_exact : logPos q11EdgeS000G011082P08LogArgument q11EdgeS000G011082P08LogK = q11EdgeS000G011082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P08LogArgument q11EdgeS000G011082P08LogK q11EdgeS000G011082P08LogDown q11EdgeS000G011082P08LogUp q11EdgeS000G011082P08LogY q11EdgeS000G011082P08LogH0 q11EdgeS000G011082P08LogP6 q11EdgeS000G011082P08LogPositive
    q11EdgeS000G011082P08LogDown_exact q11EdgeS000G011082P08LogUp_exact q11EdgeS000G011082P08LogY_exact q11EdgeS000G011082P08LogH0_exact q11EdgeS000G011082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P08LogDown = N3.frac (367569193659) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082P08LogUp = N3.frac (735138387319) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P08LogY = N3.frac (-182186620229) (917325007547) := rfl
  have hBridge7 : q11EdgeS000G011082P08LogH0 = N3.frac (1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172) (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785) := rfl
  have hBridge8 : q11EdgeS000G011082P08LogP6 = N3.frac (1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641) (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367569193659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367569193658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917325007547 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917325007546 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182186620229 : Int) * 1 < (0 : Int) * 917325007547 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182186620228 rfl
  have hBridge16 : q11EdgeS000G011082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082P08LogY) = N3.frac (182186620229) (917325007547) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182186620229) (917325007547))
  have hInt18 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182186620229 : Int) * (1481650515323654705985695022543150763267567242743802542946590502158644019939499139369162773122159951474479720834946285916172 : Int) * (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 : Int) = (-269936899747372824939744472178684601872519756366485809835174946447155282770319433260722000780491443703474105485118297783823679493443388 : Int) * 917325007547 * 1461960269491158436737073260563322915367811001547713847057762418732797769838404908023948874984695563559813238892353256494785 := rfl
  have hBridge22 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0) = N3.frac (-269936899747372824939744472178684601872519756366485809835174946447155282770319433260722000780491443703474105485118297783823679493443388) (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-269936899747372824939744472178684601872519756366485809835174946447155282770319433260722000780491443703474105485118297783823679493443388 : Int) * (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 : Int) = (-539873799494745649879488944357369203745039512732971619670349892894310565540638866521444001560982887406948210970236595567647358986886776 : Int) * 1 * 1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) = N3.frac (-539873799494745649879488944357369203745039512732971619670349892894310565540638866521444001560982887406948210970236595567647358986886776) (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (325688205126663465682214482294384645909020274550090609200036081888637360024097302444343441395855302276859316166241122535946826812245678251069286084349174827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182186620229 : Int) * (1337204258740058777121840370343686493788916658885990769886571245726280088508768080635295175957032978742852671459473816812109095333858641 : Int) * (325688205126663465682214482294384645909020274550090609200036081888637360024097302444343441395855302276859316166241122535946826812245678251069286084349174827 : Int) = (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789 : Int) * 917325007547 * 355041236690559237324354964933341755165388546389669146264631439271211280455962465694486373749289117369497557985057697569254498958473795668348241 := rfl
  have hBridge32 : ((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) = N3.frac (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789) (325688205126663465682214482294384645909020274550090609200036081888637360024097302444343441395855302276859316166241122535946826812245678251069286084349174827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917325007547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182186620229 : Int) * (-182186620229 : Int) * (841485169471103606957209 : Int) = (33191964590465872012441 : Int) * 917325007547 * 917325007547 := rfl
  have hBridge37 : (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) = N3.frac (33191964590465872012441) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082P08LogY ^ 2) = (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogY) := pow_two q11EdgeS000G011082P08LogY
  have hBridge39 : (q11EdgeS000G011082P08LogY ^ 2) = N3.frac (33191964590465872012441) (841485169471103606957209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841485169471103606957209 - (33191964590465872012441 : Int) * 1) * (841485169471103606957209 : Int) = (808293204880637734944768 : Int) * 1 * 841485169471103606957209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2)) = N3.frac (808293204880637734944768) (841485169471103606957209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (325688205126663465682214482294384645909020274550090609200036081888637360024097302444343441395855302276859316166241122535946826812245678251069286084349174827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841485169471103606957209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (312841595626829826707195274015022123650011965994758659622255904864871241739416945974346928837459008231891262827610128312847004046085834970382233746962120704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (808293204880637734944768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789 : Int) * 841485169471103606957209 * (312841595626829826707195274015022123650011965994758659622255904864871241739416945974346928837459008231891262827610128312847004046085834970382233746962120704 : Int) = (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789 : Int) * 325688205126663465682214482294384645909020274550090609200036081888637360024097302444343441395855302276859316166241122535946826812245678251069286084349174827 * (808293204880637734944768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))) = N3.frac (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789) (312841595626829826707195274015022123650011965994758659622255904864871241739416945974346928837459008231891262827610128312847004046085834970382233746962120704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (312841595626829826707195274015022123650011965994758659622255904864871241739416945974346928837459008231891262827610128312847004046085834970382233746962120704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789 : Int) * (156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 : Int) = (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789 : Int) * 1 * 312841595626829826707195274015022123650011965994758659622255904864871241739416945974346928837459008231891262827610128312847004046085834970382233746962120704 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2)))) = N3.frac (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789) (156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G011082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G011082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G011082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((735138387319 : Int) * 549755813888 - (367569193659 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G011082P08LogUp - q11EdgeS000G011082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (735138387318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367569193659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (735138387318 : Int) = (1 : Int) * 1099511627776 * (367569193659 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082P08LogUp - q11EdgeS000G011082P08LogDown) / q11EdgeS000G011082P08LogDown) = N3.frac (1) (735138387318) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-539873799494745649879488944357369203745039512732971619670349892894310565540638866521444001560982887406948210970236595567647358986886776 : Int) * 156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 - (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789 : Int) * 1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395) * (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) = (-72729387552164400487845235959826300736150560500708959418477920972842986158025184912300477922520613829690229011229765143510583739703745990926606554045896282623 : Int) * 1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 * 156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) = N3.frac (-72729387552164400487845235959826300736150560500708959418477920972842986158025184912300477922520613829690229011229765143510583739703745990926606554045896282623) (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-72729387552164400487845235959826300736150560500708959418477920972842986158025184912300477922520613829690229011229765143510583739703745990926606554045896282623 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560) * (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 : Int) = (5006671510301952814080512886200378169398233965271942963810234988862994889437842236406742527938951738944296247406311438909237028353477690471014284335297363843844755983049777 : Int) * 180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) + ((q11EdgeS000G011082P08LogK : Rat) * L2.lo)) = N3.frac (5006671510301952814080512886200378169398233965271942963810234988862994889437842236406742527938951738944296247406311438909237028353477690471014284335297363843844755983049777) (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-539873799494745649879488944357369203745039512732971619670349892894310565540638866521444001560982887406948210970236595567647358986886776 : Int) * 156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 + (243620724455676542456634885213365925451757926621793538601724084952085229770031437243339771275399698919852729503285263427716835200106460193037048789 : Int) * 1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395) * (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) = (-72729386989400526995232422884999715893275272707148148922134846802860349918708304143527857890405742183516924506369959990921625221677856678680683508130313580033 : Int) * 1341092715244391066829608450800942090811175269275626233432858314508996688393439551223510742602078017352003097552838464934668676891142395 * 156420797813414913353597637007511061825005982997379329811127952432435620869708472987173464418729504115945631413805064156423502023042917485191116873481060352 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) = N3.frac (-72729386989400526995232422884999715893275272707148148922134846802860349918708304143527857890405742183516924506369959990921625221677856678680683508130313580033) (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (735138387318 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-72729386989400526995232422884999715893275272707148148922134846802860349918708304143527857890405742183516924506369959990921625221677856678680683508130313580033 : Int) * 735138387318 + (1 : Int) * 180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560) * (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) = (-72729386989154769156176273539742426562046461132277797566706033649473094952409943692352513862524871978683618947920152041094205964552939569610046813149871386113 : Int) * 180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 * 735138387318 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) + ((q11EdgeS000G011082P08LogUp - q11EdgeS000G011082P08LogDown) / q11EdgeS000G011082P08LogDown)) = N3.frac (-72729386989154769156176273539742426562046461132277797566706033649473094952409943692352513862524871978683618947920152041094205964552939569610046813149871386113) (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-72729386989154769156176273539742426562046461132277797566706033649473094952409943692352513862524871978683618947920152041094205964552939569610046813149871386113 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560) * (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 : Int) = (5006671563994735343134165500942501620538399736677624300039537322097005998937496434577159093080653927179273532287259093601915001093055105023438608917648997507536824081963983 : Int) * 180666021474494224923405270743675276407881910361973125931852785059463142104513286300185351403632577253917204282944849100669144836614569695395739988870624706560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) + ((q11EdgeS000G011082P08LogUp - q11EdgeS000G011082P08LogDown) / q11EdgeS000G011082P08LogDown)) + ((q11EdgeS000G011082P08LogK : Rat) * L2.hi)) = N3.frac (5006671563994735343134165500942501620538399736677624300039537322097005998937496434577159093080653927179273532287259093601915001093055105023438608917648997507536824081963983) (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (319501099521 : Int) * 17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 ≤ (5006671510301952814080512886200378169398233965271942963810234988862994889437842236406742527938951738944296247406311438909237028353477690471014284335297363843844755983049777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10502001151622395477176564274715554431255901504559559693918544654222894406667202210245282674092883967974973563754687332483177142238573914312764582970899929164575374103805952 rfl
  have hInt115 : (5006671510301952814080512886200378169398233965271942963810234988862994889437842236406742527938951738944296247406311438909237028353477690471014284335297363843844755983049777 : Int) * 1099511627776 < ((319501099521 : Int)+1) * 17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6727653301130120785202631009524717748145678386833446242880770327186478123746738820274713149160039735592264698702669034691843536912443245663788379224556070835424625896194047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) + ((q11EdgeS000G011082P08LogK : Rat) * L2.lo))) = N3.frac (319501099521) 1099511627776 := root129_rdn_cert (319501099521 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((319501102949 : Int)-1) * 17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 < (5006671563994735343134165500942501620538399736677624300039537322097005998937496434577159093080653927179273532287259093601915001093055105023438608917648997507536824081963983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314909911304763577225095421169266074781015352551184685628440695935797017558089205167309471984382720885078302990339859159826904604386283264579230722092274621575791334391807 rfl
  have hInt119 : (5006671563994735343134165500942501620538399736677624300039537322097005998937496434577159093080653927179273532287259093601915001093055105023438608917648997507536824081963983 : Int) * 1099511627776 ≤ (319501102949 : Int) * 17229654452752516262379195284240272179401579891393005936799314981409372530413941030519995823252923703567238262457356367175020679151017159976552962195456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16914744541447752685154099863071006104620564538841821251170874285473575512855851825352686351268540982682159959467016508015193774546630876711973731473363725378424208665608192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) + ((q11EdgeS000G011082P08LogUp - q11EdgeS000G011082P08LogDown) / q11EdgeS000G011082P08LogDown)) + ((q11EdgeS000G011082P08LogK : Rat) * L2.hi))) = N3.frac (319501102949) 1099511627776 := root129_rup_cert (319501102949 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082P08LogPositive.lo = N3.frac (319501099521) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G011082P08LogPositive.hi = N3.frac (319501102949) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (319501099521 : Int) * 1099511627776 = (319501099521 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) + ((q11EdgeS000G011082P08LogK : Rat) * L2.lo))) = q11EdgeS000G011082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (319501102949 : Int) * 1099511627776 = (319501102949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082P08LogY * q11EdgeS000G011082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082P08LogY) * q11EdgeS000G011082P08LogP6) / ((1 : Rat) - (q11EdgeS000G011082P08LogY ^ 2))))) + ((q11EdgeS000G011082P08LogUp - q11EdgeS000G011082P08LogDown) / q11EdgeS000G011082P08LogDown)) + ((q11EdgeS000G011082P08LogK : Rat) * L2.hi))) = q11EdgeS000G011082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082P08LogValue : QI := ⟨((319501099521 : Rat) / 1099511627776), ((319501102949 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082P08LogValue_exact : logI q11EdgeS000G011082P08LogArgument = q11EdgeS000G011082P08LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P08LogArgument q11EdgeS000G011082P08LogK q11EdgeS000G011082P08LogPositive q11EdgeS000G011082P08LogValue q11EdgeS000G011082P08LogK_exact q11EdgeS000G011082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P08LogArgument = N3.frac (2089714098917934088439565183873806960235361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (2089714098917934088439565183873806960235361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2089714098917934088439565183873806960235360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P08LogPositive.lo = N3.frac (319501099521) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082P08LogPositive.hi = N3.frac (319501102949) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082P08LogValue.lo = N3.frac (319501099521) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082P08LogValue.hi = N3.frac (319501102949) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (319501099521 : Int) * 1099511627776 = (319501099521 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082P08LogPositive.lo = q11EdgeS000G011082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (319501102949 : Int) * 1099511627776 = (319501102949 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082P08LogPositive.hi = q11EdgeS000G011082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P08AtanMagnitude : Rat := ((24497691945268578941 : Rat) / 427949475000000000)
def q11EdgeS000G011082P08AtanReduced : Rat := ((427949475000000000 : Rat) / 24497691945268578941)
def q11EdgeS000G011082P08AtanRatio : Rat := ((427949475000000000 : Rat) / 24497691945268578941)
def q11EdgeS000G011082P08AtanDown : Rat := ((19207336957 : Rat) / 1099511627776)
def q11EdgeS000G011082P08AtanUp : Rat := ((9603668479 : Rat) / 549755813888)
def q11EdgeS000G011082P08AtanIndex : Nat := 0
theorem q11EdgeS000G011082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P08AtanArgument = q11EdgeS000G011082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P08AtanArgument = N3.frac (24497691945268578941) (427949475000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (427949475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427949474999999999 rfl
  have hInt5 : (0 : Int) * 427949475000000000 ≤ (24497691945268578941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24497691945268578941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P08AtanMagnitude = N3.frac (24497691945268578941) (427949475000000000) := rfl
  have hInt8 : (427949475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (427949475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24497691945268578941 : Int) * 427949475000000000 = (24497691945268578941 : Int) * 427949475000000000 := rfl
  have hBridge11 : q11EdgeS000G011082P08AtanArgument = q11EdgeS000G011082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P08AtanMagnitude = q11EdgeS000G011082P08AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P08AtanMagnitude = N3.frac (24497691945268578941) (427949475000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (427949475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427949474999999999 rfl
  have hInt5 : (1 : Int) * 427949475000000000 < (24497691945268578941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24069742470268578940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (427949475000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 427949475000000000 * (24497691945268578941 : Int) = (427949475000000000 : Int) * 1 * (24497691945268578941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P08AtanMagnitude) = N3.frac (427949475000000000) (24497691945268578941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P08AtanReduced = N3.frac (427949475000000000) (24497691945268578941) := rfl
  have hInt14 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (427949475000000000 : Int) * 24497691945268578941 = (427949475000000000 : Int) * 24497691945268578941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P08AtanMagnitude) = q11EdgeS000G011082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P08AtanIndex_exact : atIdx q11EdgeS000G011082P08AtanReduced = q11EdgeS000G011082P08AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P08AtanReduced = N3.frac (427949475000000000) (24497691945268578941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24497691945268578941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24497691945268578940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (427949475000000000 : Int) * 8 < (1 : Int) * 24497691945268578941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21074096145268578940 rfl
  have hBridge13 : q11EdgeS000G011082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P08AtanIndex]
theorem q11EdgeS000G011082P08AtanRatio_exact : (q11EdgeS000G011082P08AtanReduced - (q11EdgeS000G011082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P08AtanReduced * ((q11EdgeS000G011082P08AtanIndex : Rat) / 4)) = q11EdgeS000G011082P08AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P08AtanReduced = N3.frac (427949475000000000) (24497691945268578941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((427949475000000000 : Int) * 1 - (0 : Int) * 24497691945268578941) * (24497691945268578941 : Int) = (427949475000000000 : Int) * 24497691945268578941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P08AtanReduced - ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (427949475000000000) (24497691945268578941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (427949475000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24497691945268578941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P08AtanReduced * ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P08AtanReduced * ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (427949475000000000 : Int) * 1 * (24497691945268578941 : Int) = (427949475000000000 : Int) * 24497691945268578941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P08AtanReduced - ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P08AtanReduced * ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (427949475000000000) (24497691945268578941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P08AtanRatio = N3.frac (427949475000000000) (24497691945268578941) := rfl
  have hInt35 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24497691945268578941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (427949475000000000 : Int) * 24497691945268578941 = (427949475000000000 : Int) * 24497691945268578941 := rfl
  have hBridge38 : ((q11EdgeS000G011082P08AtanReduced - ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P08AtanReduced * ((q11EdgeS000G011082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P08AtanDown_exact : rdn q11EdgeS000G011082P08AtanRatio = q11EdgeS000G011082P08AtanDown := by
  have hBridge1 : q11EdgeS000G011082P08AtanRatio = N3.frac (427949475000000000) (24497691945268578941) := rfl
  have hInt2 : 0 < (24497691945268578941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19207336957 : Int) * 24497691945268578941 ≤ (427949475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1576220015658777463 rfl
  have hInt4 : (427949475000000000 : Int) * 1099511627776 < ((19207336957 : Int)+1) * 24497691945268578941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22921471929609801477 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P08AtanRatio) = N3.frac (19207336957) 1099511627776 := root129_rdn_cert (19207336957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19207336957 : Int) * 1099511627776 = (19207336957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P08AtanRatio) = q11EdgeS000G011082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P08AtanUp_exact : rup q11EdgeS000G011082P08AtanRatio = q11EdgeS000G011082P08AtanUp := by
  have hBridge1 : q11EdgeS000G011082P08AtanRatio = N3.frac (427949475000000000) (24497691945268578941) := rfl
  have hInt2 : 0 < (24497691945268578941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19207336958 : Int)-1) * 24497691945268578941 < (427949475000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1576220015658777462 rfl
  have hInt4 : (427949475000000000 : Int) * 1099511627776 ≤ (19207336958 : Int) * 24497691945268578941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22921471929609801478 rfl
  have hBridge5 : (rup q11EdgeS000G011082P08AtanRatio) = N3.frac (19207336958) 1099511627776 := root129_rup_cert (19207336958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P08AtanUp = N3.frac (9603668479) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19207336958 : Int) * 549755813888 = (9603668479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P08AtanRatio) = q11EdgeS000G011082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P08AtanH0 : Rat := ((8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G011082P08AtanH1 : Rat := ((2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G011082P08AtanH2 : Rat := ((1224158185219813228065746168602755860529746059069849091703086279851067881213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G011082P08AtanH3 : Rat := ((144654328741033333949742916513075802887028376339439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G011082P08AtanH4 : Rat := ((13294863719624103279589295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P08AtanP1 : Rat := ((368921792979738019849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082P08AtanP2 : Rat := ((136103289335384676906335886353639517982801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082P08AtanP3 : Rat := ((50211469532050171202011753948403197234434252402216278578617049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082P08AtanP4 : Rat := ((18524105367911436326792199646488423040888884276331141751122662872479831860131805601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082P08AtanP5 : Rat := ((6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082P08AtanP6 : Rat := ((2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082P08AtanH6_exact : hsum (-q11EdgeS000G011082P08AtanDown ^ 2) 6 0 = q11EdgeS000G011082P08AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge8 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (-368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P08AtanH5_exact : hsum (-q11EdgeS000G011082P08AtanDown ^ 2) 5 1 = q11EdgeS000G011082P08AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge8 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (-368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-368921792979738019849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH6)) = q11EdgeS000G011082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P08AtanDown ^ 2) 5 0 q11EdgeS000G011082P08AtanH6 q11EdgeS000G011082P08AtanH5 q11EdgeS000G011082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ec1d5d9322c99e6e : q11EdgeS000G011082P08AtanH4 = N3.frac (13294863719624103279589295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanH4_exact : hsum (-q11EdgeS000G011082P08AtanDown ^ 2) 4 2 = q11EdgeS000G011082P08AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge8 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (-368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P08AtanH4 = N3.frac (13294863719624103279589295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec1d5d9322c99e6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-368921792979738019849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-368921792979738019849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH5) = N3.frac (-368921792979738019849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-368921792979738019849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294863719624103279589295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH5)) = N3.frac (13294863719624103279589295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294863719624103279589295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294863719624103279589295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH5)) = q11EdgeS000G011082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P08AtanDown ^ 2) 4 1 q11EdgeS000G011082P08AtanH5 q11EdgeS000G011082P08AtanH4 q11EdgeS000G011082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_20fede805f9a9f43 : q11EdgeS000G011082P08AtanH3 = N3.frac (144654328741033333949742916513075802887028376339439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanH3_exact : hsum (-q11EdgeS000G011082P08AtanDown ^ 2) 3 3 = q11EdgeS000G011082P08AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge8 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (-368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P08AtanH3 = N3.frac (144654328741033333949742916513075802887028376339439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20fede805f9a9f43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P08AtanH4 = N3.frac (13294863719624103279589295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ec1d5d9322c99e6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-368921792979738019849 : Int) * (13294863719624103279589295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-4904764960864993203125989405173722701277916455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH4) = N3.frac (-4904764960864993203125989405173722701277916455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-4904764960864993203125989405173722701277916455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144654328741033333949742916513075802887028376339439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH4)) = N3.frac (144654328741033333949742916513075802887028376339439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144654328741033333949742916513075802887028376339439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144654328741033333949742916513075802887028376339439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH4)) = q11EdgeS000G011082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P08AtanDown ^ 2) 3 2 q11EdgeS000G011082P08AtanH4 q11EdgeS000G011082P08AtanH3 q11EdgeS000G011082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8c348abe4e6cbf5b : q11EdgeS000G011082P08AtanH2 = N3.frac (1224158185219813228065746168602755860529746059069849091703086279851067881213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanH2_exact : hsum (-q11EdgeS000G011082P08AtanDown ^ 2) 2 4 = q11EdgeS000G011082P08AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge8 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (-368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P08AtanH2 = N3.frac (1224158185219813228065746168602755860529746059069849091703086279851067881213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c348abe4e6cbf5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P08AtanH3 = N3.frac (144654328741033333949742916513075802887028376339439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_20fede805f9a9f43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-368921792979738019849 : Int) * (144654328741033333949742916513075802887028376339439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-53366134321422467095799882417334187740056292990969255037363528943524711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH3) = N3.frac (-53366134321422467095799882417334187740056292990969255037363528943524711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-53366134321422467095799882417334187740056292990969255037363528943524711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224158185219813228065746168602755860529746059069849091703086279851067881213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH3)) = N3.frac (1224158185219813228065746168602755860529746059069849091703086279851067881213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224158185219813228065746168602755860529746059069849091703086279851067881213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224158185219813228065746168602755860529746059069849091703086279851067881213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH3)) = q11EdgeS000G011082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P08AtanDown ^ 2) 2 3 q11EdgeS000G011082P08AtanH3 q11EdgeS000G011082P08AtanH2 q11EdgeS000G011082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_617dda2057c79782 : q11EdgeS000G011082P08AtanH1 = N3.frac (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanH1_exact : hsum (-q11EdgeS000G011082P08AtanDown ^ 2) 1 5 = q11EdgeS000G011082P08AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge8 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (-368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P08AtanH1 = N3.frac (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_617dda2057c79782
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P08AtanH2 = N3.frac (1224158185219813228065746168602755860529746059069849091703086279851067881213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8c348abe4e6cbf5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-368921792979738019849 : Int) * (1224158185219813228065746168602755860529746059069849091703086279851067881213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-451618632582115726372524961204813611816658507296780000156580258177702422714028206263708568196837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH2) = N3.frac (-451618632582115726372524961204813611816658507296780000156580258177702422714028206263708568196837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-451618632582115726372524961204813611816658507296780000156580258177702422714028206263708568196837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH2)) = N3.frac (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH2)) = q11EdgeS000G011082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P08AtanDown ^ 2) 1 4 q11EdgeS000G011082P08AtanH2 q11EdgeS000G011082P08AtanH1 q11EdgeS000G011082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c68756d5ca68b08f : q11EdgeS000G011082P08AtanH0 = N3.frac (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanH0_exact : hsum (-q11EdgeS000G011082P08AtanDown ^ 2) 0 6 = q11EdgeS000G011082P08AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge8 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (-368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P08AtanH0 = N3.frac (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c68756d5ca68b08f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P08AtanH1 = N3.frac (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_617dda2057c79782
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-368921792979738019849 : Int) * (2466613407856069029439877545664627878754307064814637169288676476776486080853925807070257501843548443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-909987441014122800362559271707637260229698282641862152785389811590910115626667506399541448718538484109105474540527045107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH1) = N3.frac (-909987441014122800362559271707637260229698282641862152785389811590910115626667506399541448718538484109105474540527045107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-909987441014122800362559271707637260229698282641862152785389811590910115626667506399541448718538484109105474540527045107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH1)) = N3.frac (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P08AtanDown ^ 2)) * q11EdgeS000G011082P08AtanH1)) = q11EdgeS000G011082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P08AtanDown ^ 2) 0 5 q11EdgeS000G011082P08AtanH1 q11EdgeS000G011082P08AtanH0 q11EdgeS000G011082P08AtanH1_exact hBridge33
theorem q11EdgeS000G011082P08AtanP0_exact : (q11EdgeS000G011082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P08AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ecd0df441547b703 : q11EdgeS000G011082P08AtanP1 = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanP1_exact : (q11EdgeS000G011082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P08AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P08AtanP1 = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecd0df441547b703
  have hBridge2 : q11EdgeS000G011082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge10 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (368921792979738019849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08AtanP0 * (q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (368921792979738019849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (368921792979738019849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P08AtanP0 * (q11EdgeS000G011082P08AtanDown ^ 2)) = q11EdgeS000G011082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08AtanDown ^ 2) 0 q11EdgeS000G011082P08AtanP0 q11EdgeS000G011082P08AtanP1 q11EdgeS000G011082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3fd17e6d5ab5a6fd : q11EdgeS000G011082P08AtanP2 = N3.frac (136103289335384676906335886353639517982801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanP2_exact : (q11EdgeS000G011082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P08AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P08AtanP2 = N3.frac (136103289335384676906335886353639517982801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd17e6d5ab5a6fd
  have hBridge2 : q11EdgeS000G011082P08AtanP1 = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecd0df441547b703
  have hBridge3 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge10 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (368921792979738019849 : Int) * (368921792979738019849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (136103289335384676906335886353639517982801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08AtanP1 * (q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (136103289335384676906335886353639517982801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (136103289335384676906335886353639517982801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (136103289335384676906335886353639517982801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P08AtanP1 * (q11EdgeS000G011082P08AtanDown ^ 2)) = q11EdgeS000G011082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08AtanDown ^ 2) 1 q11EdgeS000G011082P08AtanP1 q11EdgeS000G011082P08AtanP2 q11EdgeS000G011082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a8eb41059937ece : q11EdgeS000G011082P08AtanP3 = N3.frac (50211469532050171202011753948403197234434252402216278578617049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanP3_exact : (q11EdgeS000G011082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P08AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P08AtanP3 = N3.frac (50211469532050171202011753948403197234434252402216278578617049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a8eb41059937ece
  have hBridge2 : q11EdgeS000G011082P08AtanP2 = N3.frac (136103289335384676906335886353639517982801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3fd17e6d5ab5a6fd
  have hBridge3 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge10 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (136103289335384676906335886353639517982801 : Int) * (368921792979738019849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (50211469532050171202011753948403197234434252402216278578617049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08AtanP2 * (q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (50211469532050171202011753948403197234434252402216278578617049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50211469532050171202011753948403197234434252402216278578617049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (50211469532050171202011753948403197234434252402216278578617049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P08AtanP2 * (q11EdgeS000G011082P08AtanDown ^ 2)) = q11EdgeS000G011082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08AtanDown ^ 2) 2 q11EdgeS000G011082P08AtanP2 q11EdgeS000G011082P08AtanP3 q11EdgeS000G011082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f596a90a6366f86b : q11EdgeS000G011082P08AtanP4 = N3.frac (18524105367911436326792199646488423040888884276331141751122662872479831860131805601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanP4_exact : (q11EdgeS000G011082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P08AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P08AtanP4 = N3.frac (18524105367911436326792199646488423040888884276331141751122662872479831860131805601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f596a90a6366f86b
  have hBridge2 : q11EdgeS000G011082P08AtanP3 = N3.frac (50211469532050171202011753948403197234434252402216278578617049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a8eb41059937ece
  have hBridge3 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge10 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50211469532050171202011753948403197234434252402216278578617049 : Int) * (368921792979738019849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (18524105367911436326792199646488423040888884276331141751122662872479831860131805601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08AtanP3 * (q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (18524105367911436326792199646488423040888884276331141751122662872479831860131805601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18524105367911436326792199646488423040888884276331141751122662872479831860131805601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (18524105367911436326792199646488423040888884276331141751122662872479831860131805601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P08AtanP3 * (q11EdgeS000G011082P08AtanDown ^ 2)) = q11EdgeS000G011082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08AtanDown ^ 2) 3 q11EdgeS000G011082P08AtanP3 q11EdgeS000G011082P08AtanP4 q11EdgeS000G011082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d8bbb17d731d43c7 : q11EdgeS000G011082P08AtanP5 = N3.frac (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanP5_exact : (q11EdgeS000G011082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P08AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P08AtanP5 = N3.frac (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d8bbb17d731d43c7
  have hBridge2 : q11EdgeS000G011082P08AtanP4 = N3.frac (18524105367911436326792199646488423040888884276331141751122662872479831860131805601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f596a90a6366f86b
  have hBridge3 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge10 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18524105367911436326792199646488423040888884276331141751122662872479831860131805601 : Int) * (368921792979738019849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08AtanP4 * (q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P08AtanP4 * (q11EdgeS000G011082P08AtanDown ^ 2)) = q11EdgeS000G011082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08AtanDown ^ 2) 4 q11EdgeS000G011082P08AtanP4 q11EdgeS000G011082P08AtanP5 q11EdgeS000G011082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac3f9d3bbb0c8c0b : q11EdgeS000G011082P08AtanP6 = N3.frac (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanP6_exact : (q11EdgeS000G011082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P08AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P08AtanP6 = N3.frac (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac3f9d3bbb0c8c0b
  have hBridge2 : q11EdgeS000G011082P08AtanP5 = N3.frac (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d8bbb17d731d43c7
  have hBridge3 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19207336957 : Int) * (19207336957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (368921792979738019849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P08AtanDown ^ 2) = (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanDown) := pow_two q11EdgeS000G011082P08AtanDown
  have hBridge10 : (q11EdgeS000G011082P08AtanDown ^ 2) = N3.frac (368921792979738019849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6833946165675476699605858156817111283248461856487810641957774956585375149089899941350554539668747374249 : Int) * (368921792979738019849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P08AtanP5 * (q11EdgeS000G011082P08AtanDown ^ 2)) = N3.frac (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P08AtanP5 * (q11EdgeS000G011082P08AtanDown ^ 2)) = q11EdgeS000G011082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P08AtanDown ^ 2) 5 q11EdgeS000G011082P08AtanP5 q11EdgeS000G011082P08AtanP6 q11EdgeS000G011082P08AtanP5_exact hBridge19
def q11EdgeS000G011082P08AtanSeries : QI := ⟨((2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Rat) / (45045 * 2 ^ 520)), ((2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G011082P08AtanShifted : QI := ⟨((2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Rat) / (45045 * 2 ^ 520)), ((2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G011082P08AtanPositive : QI := ⟨((4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G011082P08AtanValue : QI := ⟨((1707903442665 : Rat) / 1099511627776), ((1707903442667 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b5d697ded65b8fad : q11EdgeS000G011082P08AtanSeries.lo = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_216e041e4dbdc1ab : q11EdgeS000G011082P08AtanSeries.hi = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanSeries_exact : atser q11EdgeS000G011082P08AtanRatio = q11EdgeS000G011082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P08AtanRatio q11EdgeS000G011082P08AtanDown q11EdgeS000G011082P08AtanUp q11EdgeS000G011082P08AtanH0 q11EdgeS000G011082P08AtanP6 q11EdgeS000G011082P08AtanSeries
    q11EdgeS000G011082P08AtanDown_exact q11EdgeS000G011082P08AtanUp_exact q11EdgeS000G011082P08AtanH0_exact q11EdgeS000G011082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P08AtanDown = N3.frac (19207336957) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P08AtanUp = N3.frac (9603668479) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082P08AtanH0 = N3.frac (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c68756d5ca68b08f
  have hBridge7 : q11EdgeS000G011082P08AtanP6 = N3.frac (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac3f9d3bbb0c8c0b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19207336957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19207336957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (19207336957 : Int) * (8946585840130124140357397371718728507292200873870617609805449280601753100172728071885321607666959047441295385411029537502733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (171840088846104227090084493726147800667162933842562809253231211547291115519936962978634290380772237059724709144158826271094861039403481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanH0) = N3.frac (171840088846104227090084493726147800667162933842562809253231211547291115519936962978634290380772237059724709144158826271094861039403481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19207336957 : Int) * (2521191672568002638586396518121766980199803658429253311738106737473178753629430446545893203992662907156372007044933393468401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (48425377988196040175794008079976335144933976052692001704461979443879283070853757298801947533623414213467643828954413527969040938995757 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanP6) = N3.frac (48425377988196040175794008079976335144933976052692001704461979443879283070853757298801947533623414213467643828954413527969040938995757) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (48425377988196040175794008079976335144933976052692001704461979443879283070853757298801947533623414213467643828954413527969040938995757 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (48425377988196040175794008079976335144933976052692001704461979443879283070853757298801947533623414213467643828954413527969040938995757 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanP6) / (13 : Rat)) = N3.frac (48425377988196040175794008079976335144933976052692001704461979443879283070853757298801947533623414213467643828954413527969040938995757) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((171840088846104227090084493726147800667162933842562809253231211547291115519936962978634290380772237059724709144158826271094861039403481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (48425377988196040175794008079976335144933976052692001704461979443879283070853757298801947533623414213467643828954413527969040938995757 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanH0) - ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanP6) / (13 : Rat))) = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((171840088846104227090084493726147800667162933842562809253231211547291115519936962978634290380772237059724709144158826271094861039403481 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (48425377988196040175794008079976335144933976052692001704461979443879283070853757298801947533623414213467643828954413527969040938995757 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2700644963262054245881239787915372000857805037642721893116591573864550755613658066221213578170042707359341390135590005681642239964818397677191978125367946080533 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanH0) + ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanP6) / (13 : Rat))) = N3.frac (2700644963262054245881239787915372000857805037642721893116591573864550755613658066221213578170042707359341390135590005681642239964818397677191978125367946080533) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9603668479 : Int) * 1099511627776 - (19207336957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082P08AtanUp - q11EdgeS000G011082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2700644963262054245881239787915372000857805037642721893116591573864550755613658066221213578170042707359341390135590005681642239964818397677191978125367946080533 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanH0) + ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P08AtanUp - q11EdgeS000G011082P08AtanDown)) = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P08AtanSeries.lo = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5d697ded65b8fad
  have hBridge52 : q11EdgeS000G011082P08AtanSeries.hi = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216e041e4dbdc1ab
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanH0) - ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanP6) / (13 : Rat))) = q11EdgeS000G011082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanH0) + ((q11EdgeS000G011082P08AtanDown * q11EdgeS000G011082P08AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P08AtanUp - q11EdgeS000G011082P08AtanDown)) = q11EdgeS000G011082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ef0b8f3ce2a1dd1a : q11EdgeS000G011082P08AtanShifted.lo = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aea6293d1fc90b81 : q11EdgeS000G011082P08AtanShifted.hi = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanShifted_exact : atanS q11EdgeS000G011082P08AtanReduced = q11EdgeS000G011082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P08AtanReduced q11EdgeS000G011082P08AtanRatio q11EdgeS000G011082P08AtanIndex q11EdgeS000G011082P08AtanSeries q11EdgeS000G011082P08AtanShifted
    q11EdgeS000G011082P08AtanIndex_exact q11EdgeS000G011082P08AtanRatio_exact q11EdgeS000G011082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P08AtanSeries.lo = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b5d697ded65b8fad
  have hBridge5 : q11EdgeS000G011082P08AtanSeries.hi = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_216e041e4dbdc1ab
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P08AtanSeries.lo) = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P08AtanSeries.hi) = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P08AtanShifted.lo = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef0b8f3ce2a1dd1a
  have hBridge17 : q11EdgeS000G011082P08AtanShifted.hi = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aea6293d1fc90b81
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P08AtanSeries.lo) = q11EdgeS000G011082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P08AtanSeries.hi) = q11EdgeS000G011082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7389d4b36d00e9fd : q11EdgeS000G011082P08AtanPositive.lo = N3.frac (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_270a9cc648b1d1b8 : q11EdgeS000G011082P08AtanPositive.hi = N3.frac (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P08AtanPositive_exact : atanP q11EdgeS000G011082P08AtanMagnitude = q11EdgeS000G011082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P08AtanMagnitude q11EdgeS000G011082P08AtanReduced q11EdgeS000G011082P08AtanShifted q11EdgeS000G011082P08AtanPositive
    q11EdgeS000G011082P08AtanReduced_exact q11EdgeS000G011082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P08AtanMagnitude = N3.frac (24497691945268578941) (427949475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (427949475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427949474999999999 rfl
  have hInt7 : (1 : Int) * 427949475000000000 < (24497691945268578941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24069742470268578940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P08AtanShifted.lo = N3.frac (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ef0b8f3ce2a1dd1a
  have hBridge24 : q11EdgeS000G011082P08AtanShifted.hi = N3.frac (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aea6293d1fc90b81
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2700644963402673409330223657977956048073838213885167496452935199355001480859982936196349920528361895771836385976484409794006001293143851741665518936989787058453 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P08AtanShifted.hi) = N3.frac (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (2700644963262054245880904200045913802299386785166727657114037181410505600041846144703667494738361690821260692639181995421142909193083743591443152671660705484523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P08AtanShifted.lo) = N3.frac (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P08AtanPositive.lo = N3.frac (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7389d4b36d00e9fd
  have hBridge46 : q11EdgeS000G011082P08AtanPositive.hi = N3.frac (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_270a9cc648b1d1b8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P08AtanShifted.hi) = q11EdgeS000G011082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P08AtanShifted.lo) = q11EdgeS000G011082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P08AtanValue_exact : atanI q11EdgeS000G011082P08AtanArgument = q11EdgeS000G011082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P08AtanArgument q11EdgeS000G011082P08AtanMagnitude q11EdgeS000G011082P08AtanPositive q11EdgeS000G011082P08AtanValue
    q11EdgeS000G011082P08AtanMagnitude_exact q11EdgeS000G011082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P08AtanArgument = N3.frac (24497691945268578941) (427949475000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (427949475000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427949474999999999 rfl
  have hInt7 : (0 : Int) * 427949475000000000 ≤ (24497691945268578941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24497691945268578941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P08AtanPositive.lo = N3.frac (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7389d4b36d00e9fd
  have hBridge10 : q11EdgeS000G011082P08AtanPositive.hi = N3.frac (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_270a9cc648b1d1b8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1707903442665 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 574202381038961089334818349116221229532611107696714283879183160651383006957856914066204790980673698717230747113230869299867775622320872871761515626845845440112748749737951232 rfl
  have hInt13 : (4580763880905518853742659222819288720620318054373353399795235771377099238773418317120759315140251329402029037647223733014087659778707438754927195150861580841894825590716311807 : Int) * 1099511627776 < ((1707903442665 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2374795217614673121360064248755762846699361711583482784966314032866423930223114392428133235195733356460003066617287998672336050799867277729982154878422992959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P08AtanPositive.lo) = N3.frac (1707903442665) 1099511627776 := root129_rdn_cert (1707903442665 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1707903442667 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 574202397258284627066780834444117345995177974531844311829827000670630936765522859383145552411058824321082355276952788124872406140677388408271244290192565945878453218101428223 rfl
  have hInt17 : (4580763880908200951448927180209759235533931387740796355442106428357268227215525914620420081885444214745966481206322748544583186530542942262082189469612862048507860654668437249 : Int) * 1099511627776 ≤ (1707903442667 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2374795201395349583628101763427866730236794844748352757015670192847176000415448447111192473765348230856151458453566079847331420281510762193472426215076272454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G011082P08AtanPositive.hi) = N3.frac (1707903442667) 1099511627776 := root129_rup_cert (1707903442667 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P08AtanValue.lo = N3.frac (1707903442665) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G011082P08AtanValue.hi = N3.frac (1707903442667) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707903442665 : Int) * 1099511627776 = (1707903442665 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P08AtanPositive.lo) = q11EdgeS000G011082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707903442667 : Int) * 1099511627776 = (1707903442667 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P08AtanPositive.hi) = q11EdgeS000G011082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P08 : EV := ⟨⟨((-1052057170139 : Rat) / 1099511627776), ((-263014292039 : Rat) / 274877906944)⟩, ⟨((319501099521 : Rat) / 2199023255552), ((319501102949 : Rat) / 2199023255552)⟩, ⟨((1707903442665 : Rat) / 1099511627776), ((1707903442667 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G011082P08AtU_exact : edge q11EdgeS000G011082P08U q11EdgeS000G011082Y = q11EdgeS000G011082P08 := by
  refine q11Edge082_exact q11EdgeS000G011082P08U q11EdgeS000G011082Y q11EdgeS000G011082P08LogArgument q11EdgeS000G011082P08AtanArgument q11EdgeS000G011082P08LogValue q11EdgeS000G011082P08AtanValue q11EdgeS000G011082P08
    q11EdgeS000G011082P08LogArgument_exact q11EdgeS000G011082P08AtanArgument_exact q11EdgeS000G011082P08LogValue_exact q11EdgeS000G011082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P08U = N3.frac (1445363824770846157519) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (1445363824770846157519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1445363824770846157519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P08LogValue.lo = N3.frac (319501099521) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082P08LogValue.hi = N3.frac (319501102949) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (319501099521 : Int) * (2199023255552 : Int) = (319501099521 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.lo) = N3.frac (319501099521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (319501102949 : Int) * (2199023255552 : Int) = (319501102949 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.hi) = N3.frac (319501102949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P08AtanValue.lo = N3.frac (1707903442665) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G011082P08AtanValue.hi = N3.frac (1707903442667) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((319501099521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879522156031 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1879522156031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1445363824770846157519 : Int) * (-1879522156031 : Int) * (2748992933527801330034865602560000 : Int) = (-2716593332182513254492322721847089 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2716593332182513254492322721847089) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (1707903442665 : Int) * (4295301458637189578179477504 : Int) = (134759020364723692817578125 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.lo) = N3.frac (134759020364723692817578125) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2716593332182513254492322721847089 : Int) * 4295301458637189578179477504 + (134759020364723692817578125 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-2630347559149090091089072721847089 : Int) * 2748992933527801330034865602560000 * 4295301458637189578179477504 := rfl
  have hBridge57 : ((q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.lo)) = N3.frac (-2630347559149090091089072721847089) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((319501102949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1879522152603 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1879522152603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1445363824770846157519 : Int) * (-1879522152603 : Int) * (2748992933527801330034865602560000 : Int) = (-2716593327227806063177862093871957 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2716593327227806063177862093871957) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (1707903442667 : Int) * (4295301458637189578179477504 : Int) = (134759020364881499186484375 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.hi) = N3.frac (134759020364881499186484375) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2716593327227806063177862093871957 : Int) * 4295301458637189578179477504 + (134759020364881499186484375 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-2630347554194281903698512093871957 : Int) * 2748992933527801330034865602560000 * 4295301458637189578179477504 := rfl
  have hBridge77 : ((q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.hi)) = N3.frac (-2630347554194281903698512093871957) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1052057170139 : Int) * 2748992933527801330034865602560000 ≤ (-2630347559149090091089072721847089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2722313836462631029932970198695936 rfl
  have hInt80 : (-2630347559149090091089072721847089 : Int) * 1099511627776 < ((-1052057170139 : Int)+1) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26679097065170300101895403864063 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.lo))) = N3.frac (-1052057170139) 1099511627776 := root129_rdn_cert (-1052057170139 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1052057168156 : Int)-1) * 2748992933527801330034865602560000 < (-2630347554194281903698512093871957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2087535020007748822983494093242367 rfl
  have hInt84 : (-2630347554194281903698512093871957 : Int) * 1099511627776 ≤ (-1052057168156 : Int) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661457913520052507051371509317632 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.hi))) = N3.frac (-1052057168156) 1099511627776 := root129_rup_cert (-1052057168156 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P08.g.lo = N3.frac (-1052057170139) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1052057170139 : Int) * 1099511627776 = (-1052057170139 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.lo))) = q11EdgeS000G011082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P08.g.hi = N3.frac (-263014292039) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1052057168156 : Int) * 274877906944 = (-263014292039 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P08AtanValue.hi))) = q11EdgeS000G011082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P08.l.lo = N3.frac (319501099521) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (319501099521 : Int) * 2199023255552 = (319501099521 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.lo) = q11EdgeS000G011082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P08.l.hi = N3.frac (319501102949) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (319501102949 : Int) * 2199023255552 = (319501102949 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P08LogValue.hi) = q11EdgeS000G011082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P08.a.lo = N3.frac (1707903442665) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1707903442665 : Int) * 1099511627776 = (1707903442665 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G011082P08AtanValue.lo = q11EdgeS000G011082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P08.a.hi = N3.frac (1707903442667) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1707903442667 : Int) * 1099511627776 = (1707903442667 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G011082P08AtanValue.hi = q11EdgeS000G011082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P08_exact : edge (q11EdgeS000G011082X - pinnedEdge 8) q11EdgeS000G011082Y = q11EdgeS000G011082P08 := by
  rw [q11EdgeS000G011082P08U_exact]
  exact q11EdgeS000G011082P08AtU_exact

end Li2Lean.P0.Q11Data
end
