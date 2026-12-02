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
def q11EdgeS000G011082F00U : Rat := ((3633034019493756616269 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082F00LogArgument : Rat := ((13199573699760686341217632306331412515480361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082F00AtanArgument : Rat := ((1211011339831252205423 : Rat) / 8416339675000000000)
theorem q11EdgeS000G011082F00U_exact : q11EdgeS000G011082X + frequencyEdge 0 = q11EdgeS000G011082F00U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 2 + (1 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (3633034019493756616269 : Int) * 1250097254127377405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G011082X + frequencyEdge 0) = N3.frac (3633034019493756616269) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082F00U = N3.frac (3633034019493756616269) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633034019493756616269 : Int) * 1250097254127377405000 = (3633034019493756616269 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X + frequencyEdge 0) = q11EdgeS000G011082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082F00LogArgument_exact : q11EdgeS000G011082F00U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082F00LogArgument := by
  have hBridge1 : q11EdgeS000G011082F00U = N3.frac (3633034019493756616269) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633034019493756616269 : Int) * (3633034019493756616269 : Int) * (1562743144776808804440516743304534025000000 : Int) = (13198936186798961529267007306331412515480361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082F00U * q11EdgeS000G011082F00U) = N3.frac (13198936186798961529267007306331412515480361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00U ^ 2) = (q11EdgeS000G011082F00U * q11EdgeS000G011082F00U) := pow_two q11EdgeS000G011082F00U
  have hBridge8 : (q11EdgeS000G011082F00U ^ 2) = N3.frac (13198936186798961529267007306331412515480361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13198936186798961529267007306331412515480361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (13199573699760686341217632306331412515480361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082F00U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (13199573699760686341217632306331412515480361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082F00LogArgument = N3.frac (13199573699760686341217632306331412515480361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13199573699760686341217632306331412515480361 : Int) * 1562743144776808804440516743304534025000000 = (13199573699760686341217632306331412515480361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082F00U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082F00AtanArgument_exact : q11EdgeS000G011082F00U / q11EdgeS000G011082Y = q11EdgeS000G011082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G011082F00U = N3.frac (3633034019493756616269) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633034019493756616269 : Int) * 250019450825475481 * (8416339675000000000 : Int) = (1211011339831252205423 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082F00U / q11EdgeS000G011082Y) = N3.frac (1211011339831252205423) (8416339675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082F00AtanArgument = N3.frac (1211011339831252205423) (8416339675000000000) := rfl
  have hInt10 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1211011339831252205423 : Int) * 8416339675000000000 = (1211011339831252205423 : Int) * 8416339675000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082F00U / q11EdgeS000G011082Y) = q11EdgeS000G011082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082F00LogK : Int := 3
def q11EdgeS000G011082F00LogDown : Rat := ((1160866135701 : Rat) / 1099511627776)
def q11EdgeS000G011082F00LogUp : Rat := ((580433067851 : Rat) / 549755813888)
def q11EdgeS000G011082F00LogY : Rat := ((61354507925 : Rat) / 2260377763477)
theorem q11EdgeS000G011082F00LogK_exact : logRed q11EdgeS000G011082F00LogArgument = q11EdgeS000G011082F00LogK := by
  have hBridge1 : q11EdgeS000G011082F00LogArgument = N3.frac (13199573699760686341217632306331412515480361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (432491221064103405314508714132272259153241 : Int) * 13199573699760686341217632306331412515480361 + (-3652999385097569291531724318241975307689769 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082F00LogArgument.num = (13199573699760686341217632306331412515480361 : Int) ∧ q11EdgeS000G011082F00LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (432491221064103405314508714132272259153241) (-3652999385097569291531724318241975307689769) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13199573699760686341217632306331412515480361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13199573699760686341217632306331412515480361 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13199573699760686341217632306331412515480361 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562743144776808804440516743304534025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562743144776808804440516743304534025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562743144776808804440516743304534025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12501945158214470435524133946436272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13199573699760686341217632306331412515480361 : Int) * 1 * (12501945158214470435524133946436272200000000 : Int) = (13199573699760686341217632306331412515480361 : Int) * 1562743144776808804440516743304534025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082F00LogArgument / pow2z (3 : Int)) = N3.frac (13199573699760686341217632306331412515480361) (12501945158214470435524133946436272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12501945158214470435524133946436272200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501945158214470435524133946436272199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13199573699760686341217632306331412515480361 : Int) * 3 ≤ (4 : Int) * 12501945158214470435524133946436272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10409059533575822718443638866750851253558917 rfl
  have hBridge42 : (q11EdgeS000G011082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12501945158214470435524133946436272200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12501945158214470435524133946436272199999999 rfl
  have hInt45 : (2 : Int) * 12501945158214470435524133946436272200000000 ≤ (13199573699760686341217632306331412515480361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14594830782853118152604629026121693146441083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G011082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13199573699760686341217632306331412515480361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G011082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G011082F00LogDown_exact : rdn (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK) = q11EdgeS000G011082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogArgument = N3.frac (13199573699760686341217632306331412515480361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501945158214470435524133946436272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13199573699760686341217632306331412515480361 : Int) * 1 * (12501945158214470435524133946436272200000000 : Int) = (13199573699760686341217632306331412515480361 : Int) * 1562743144776808804440516743304534025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK) = N3.frac (13199573699760686341217632306331412515480361) (12501945158214470435524133946436272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501945158214470435524133946436272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160866135701 : Int) * 12501945158214470435524133946436272200000000 ≤ (13199573699760686341217632306331412515480361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10891589216156810082906216743376709470107136 rfl
  have hInt18 : (13199573699760686341217632306331412515480361 : Int) * 1099511627776 < ((1160866135701 : Int)+1) * 12501945158214470435524133946436272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1610355942057660352617917203059562729892863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK)) = N3.frac (1160866135701) 1099511627776 := root129_rdn_cert (1160866135701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F00LogDown = N3.frac (1160866135701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160866135701 : Int) * 1099511627776 = (1160866135701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK)) = q11EdgeS000G011082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F00LogUp_exact : rup (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK) = q11EdgeS000G011082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G011082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G011082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogArgument = N3.frac (13199573699760686341217632306331412515480361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501945158214470435524133946436272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13199573699760686341217632306331412515480361 : Int) * 1 * (12501945158214470435524133946436272200000000 : Int) = (13199573699760686341217632306331412515480361 : Int) * 1562743144776808804440516743304534025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK) = N3.frac (13199573699760686341217632306331412515480361) (12501945158214470435524133946436272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501945158214470435524133946436272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160866135702 : Int)-1) * 12501945158214470435524133946436272200000000 < (13199573699760686341217632306331412515480361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10891589216156810082906216743376709470107135 rfl
  have hInt18 : (13199573699760686341217632306331412515480361 : Int) * 1099511627776 ≤ (1160866135702 : Int) * 12501945158214470435524133946436272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1610355942057660352617917203059562729892864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK)) = N3.frac (1160866135702) 1099511627776 := root129_rup_cert (1160866135702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082F00LogUp = N3.frac (580433067851) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160866135702 : Int) * 549755813888 = (580433067851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082F00LogArgument / pow2z q11EdgeS000G011082F00LogK)) = q11EdgeS000G011082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082F00LogY_exact : logCoordinate q11EdgeS000G011082F00LogDown = q11EdgeS000G011082F00LogY := by
  have hBridge1 : q11EdgeS000G011082F00LogDown = N3.frac (1160866135701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160866135701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61354507925 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082F00LogDown - (1 : Rat)) = N3.frac (61354507925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160866135701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260377763477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082F00LogDown + (1 : Rat)) = N3.frac (2260377763477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61354507925 : Int) * 1099511627776 * (2260377763477 : Int) = (61354507925 : Int) * 1099511627776 * (2260377763477 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082F00LogDown - (1 : Rat)) / (q11EdgeS000G011082F00LogDown + (1 : Rat))) = N3.frac (61354507925) (2260377763477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082F00LogDown = ((q11EdgeS000G011082F00LogDown - (1 : Rat)) / (q11EdgeS000G011082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082F00LogDown = N3.frac (61354507925) (2260377763477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt23 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61354507925 : Int) * 2260377763477 = (61354507925 : Int) * 2260377763477 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082F00LogDown = q11EdgeS000G011082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082F00LogH0 : Rat := ((2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132 : Rat) / 2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757)
def q11EdgeS000G011082F00LogH1 : Rat := ((157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911 : Rat) / 472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733)
def q11EdgeS000G011082F00LogH2 : Rat := ((92480041548151512712011261474312570428824903817696773505327867618048140473952 : Rat) / 462156852215782179951105972019327691231507250512209763307866686951785512510385)
def q11EdgeS000G011082F00LogH3 : Rat := ((2585879285943054477061848374291869469462895686429759 : Rat) / 18090781975021646256571094374645922056171315658955813)
def q11EdgeS000G011082F00LogH4 : Rat := ((56236263350618600096675444 : Rat) / 505821455728507170957823371)
def q11EdgeS000G011082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F00LogP1 : Rat := ((3764375642718887805625 : Rat) / 5109307633621284555129529)
def q11EdgeS000G011082F00LogP2 : Rat := ((14170523979495239654167960849576327781640625 : Rat) / 26105024494980730528962618145232210759265967761841)
def q11EdgeS000G011082F00LogP3 : Rat := ((53343175312975804497278150929073043581348700537545603068603515625 : Rat) / 133378600928075665209554393079171050860463852961676699367349693203978502889)
def q11EdgeS000G011082F00LogP4 : Rat := ((200803749853449603230722775339969531103092369127424733163032945687672053930816650390625 : Rat) / 681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281)
def q11EdgeS000G011082F00LogP5 : Rat := ((755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625 : Rat) / 3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649)
def q11EdgeS000G011082F00LogP6 : Rat := ((2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625 : Rat) / 17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321)
theorem q11EdgeS000G011082F00LogH6_exact : hsum (q11EdgeS000G011082F00LogY ^ 2) 6 0 = q11EdgeS000G011082F00LogH6 := by
  have hBridge1 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt2 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge6 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge8 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082F00LogH5_exact : hsum (q11EdgeS000G011082F00LogY ^ 2) 5 1 = q11EdgeS000G011082F00LogH5 := by
  have hBridge1 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt2 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge6 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge8 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3764375642718887805625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109307633621284555129529 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH6)) = q11EdgeS000G011082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 5 0 q11EdgeS000G011082F00LogH6 q11EdgeS000G011082F00LogH5 q11EdgeS000G011082F00LogH6_exact hBridge32
theorem q11EdgeS000G011082F00LogH4_exact : hsum (q11EdgeS000G011082F00LogY ^ 2) 4 2 = q11EdgeS000G011082F00LogH4 := by
  have hBridge1 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt2 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge6 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge8 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogH4 = N3.frac (56236263350618600096675444) (505821455728507170957823371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56202383969834130106424819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3764375642718887805625 : Int) * (1 : Int) * (56202383969834130106424819 : Int) = (3764375642718887805625 : Int) * 5109307633621284555129529 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH5) = N3.frac (3764375642718887805625) (56202383969834130106424819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56202383969834130106424819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505821455728507170957823371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56202383969834130106424819 + (3764375642718887805625 : Int) * 9) * (505821455728507170957823371 : Int) = (56236263350618600096675444 : Int) * 9 * 56202383969834130106424819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH5)) = N3.frac (56236263350618600096675444) (505821455728507170957823371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505821455728507170957823371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505821455728507170957823371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56236263350618600096675444 : Int) * 505821455728507170957823371 = (56236263350618600096675444 : Int) * 505821455728507170957823371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH5)) = q11EdgeS000G011082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 4 1 q11EdgeS000G011082F00LogH5 q11EdgeS000G011082F00LogH4 q11EdgeS000G011082F00LogH5_exact hBridge32
theorem q11EdgeS000G011082F00LogH3_exact : hsum (q11EdgeS000G011082F00LogY ^ 2) 3 3 = q11EdgeS000G011082F00LogH3 := by
  have hBridge1 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt2 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge6 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge8 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogH3 = N3.frac (2585879285943054477061848374291869469462895686429759) (18090781975021646256571094374645922056171315658955813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F00LogH4 = N3.frac (56236263350618600096675444) (505821455728507170957823371) := rfl
  have hInt19 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505821455728507170957823371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2584397425003092322367299196377988865167330808422259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3764375642718887805625 : Int) * (56236263350618600096675444 : Int) * (2584397425003092322367299196377988865167330808422259 : Int) = (211694419994593527792739701982943470794982572500 : Int) * 5109307633621284555129529 * 505821455728507170957823371 := rfl
  have hBridge23 : ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH4) = N3.frac (211694419994593527792739701982943470794982572500) (2584397425003092322367299196377988865167330808422259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2584397425003092322367299196377988865167330808422259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18090781975021646256571094374645922056171315658955813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2584397425003092322367299196377988865167330808422259 + (211694419994593527792739701982943470794982572500 : Int) * 7) * (18090781975021646256571094374645922056171315658955813 : Int) = (2585879285943054477061848374291869469462895686429759 : Int) * 7 * 2584397425003092322367299196377988865167330808422259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH4)) = N3.frac (2585879285943054477061848374291869469462895686429759) (18090781975021646256571094374645922056171315658955813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18090781975021646256571094374645922056171315658955813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18090781975021646256571094374645922056171315658955813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2585879285943054477061848374291869469462895686429759 : Int) * 18090781975021646256571094374645922056171315658955813 = (2585879285943054477061848374291869469462895686429759 : Int) * 18090781975021646256571094374645922056171315658955813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH4)) = q11EdgeS000G011082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 3 2 q11EdgeS000G011082F00LogH4 q11EdgeS000G011082F00LogH3 q11EdgeS000G011082F00LogH4_exact hBridge32
theorem q11EdgeS000G011082F00LogH2_exact : hsum (q11EdgeS000G011082F00LogY ^ 2) 2 4 = q11EdgeS000G011082F00LogH2 := by
  have hBridge1 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt2 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge6 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge8 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogH2 = N3.frac (92480041548151512712011261474312570428824903817696773505327867618048140473952) (462156852215782179951105972019327691231507250512209763307866686951785512510385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F00LogH3 = N3.frac (2585879285943054477061848374291869469462895686429759) (18090781975021646256571094374645922056171315658955813) := rfl
  have hInt19 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18090781975021646256571094374645922056171315658955813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92431370443156435990221194403865538246301450102441952661573337390357102502077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3764375642718887805625 : Int) * (2585879285943054477061848374291869469462895686429759 : Int) * (92431370443156435990221194403865538246301450102441952661573337390357102502077 : Int) = (9734220999015344358013414089406436504690743050964168750906045538207594375 : Int) * 5109307633621284555129529 * 18090781975021646256571094374645922056171315658955813 := rfl
  have hBridge23 : ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH3) = N3.frac (9734220999015344358013414089406436504690743050964168750906045538207594375) (92431370443156435990221194403865538246301450102441952661573337390357102502077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92431370443156435990221194403865538246301450102441952661573337390357102502077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (462156852215782179951105972019327691231507250512209763307866686951785512510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92431370443156435990221194403865538246301450102441952661573337390357102502077 + (9734220999015344358013414089406436504690743050964168750906045538207594375 : Int) * 5) * (462156852215782179951105972019327691231507250512209763307866686951785512510385 : Int) = (92480041548151512712011261474312570428824903817696773505327867618048140473952 : Int) * 5 * 92431370443156435990221194403865538246301450102441952661573337390357102502077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH3)) = N3.frac (92480041548151512712011261474312570428824903817696773505327867618048140473952) (462156852215782179951105972019327691231507250512209763307866686951785512510385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (462156852215782179951105972019327691231507250512209763307866686951785512510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (462156852215782179951105972019327691231507250512209763307866686951785512510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (92480041548151512712011261474312570428824903817696773505327867618048140473952 : Int) * 462156852215782179951105972019327691231507250512209763307866686951785512510385 = (92480041548151512712011261474312570428824903817696773505327867618048140473952 : Int) * 462156852215782179951105972019327691231507250512209763307866686951785512510385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH3)) = q11EdgeS000G011082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 2 3 q11EdgeS000G011082F00LogH3 q11EdgeS000G011082F00LogH2 q11EdgeS000G011082F00LogH3_exact hBridge32
theorem q11EdgeS000G011082F00LogH1_exact : hsum (q11EdgeS000G011082F00LogY ^ 2) 1 5 = q11EdgeS000G011082F00LogH1 := by
  have hBridge1 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt2 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge6 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge8 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogH1 = N3.frac (157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911) (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F00LogH2 = N3.frac (92480041548151512712011261474312570428824903817696773505327867618048140473952) (462156852215782179951105972019327691231507250512209763307866686951785512510385) := rfl
  have hInt19 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (462156852215782179951105972019327691231507250512209763307866686951785512510385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3764375642718887805625 : Int) * (92480041548151512712011261474312570428824903817696773505327867618048140473952 : Int) * (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) = (69625923168298459742241604454431463431646925735052348615660580126413753916327673525623020150316000 : Int) * 5109307633621284555129529 * 462156852215782179951105972019327691231507250512209763307866686951785512510385 := rfl
  have hBridge23 : ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH2) = N3.frac (69625923168298459742241604454431463431646925735052348615660580126413753916327673525623020150316000) (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 + (69625923168298459742241604454431463431646925735052348615660580126413753916327673525623020150316000 : Int) * 3) * (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) = (157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911 : Int) * 3 * 472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH2)) = N3.frac (157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911) (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911 : Int) * 472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 = (157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911 : Int) * 472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH2)) = q11EdgeS000G011082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 1 4 q11EdgeS000G011082F00LogH2 q11EdgeS000G011082F00LogH1 q11EdgeS000G011082F00LogH2_exact hBridge32
theorem q11EdgeS000G011082F00LogH0_exact : hsum (q11EdgeS000G011082F00LogY ^ 2) 0 6 = q11EdgeS000G011082F00LogH0 := by
  have hBridge1 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt2 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge6 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge8 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082F00LogH0 = N3.frac (2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132) (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082F00LogH1 = N3.frac (157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911) (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733) := rfl
  have hInt19 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3764375642718887805625 : Int) * (157489728120266949754309642950370847590642608701235877948434611253736981959369401337415243237059159911 : Int) * (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) = (592850496514352797249617668046180825644478772726677977498429174157177060950442517116369446717315117702066369008724760299375 : Int) * 5109307633621284555129529 * 472260306591295953883702204037749248381632885326502476799456852020831704616359220991668860650726531733 := rfl
  have hBridge23 : ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH1) = N3.frac (592850496514352797249617668046180825644478772726677977498429174157177060950442517116369446717315117702066369008724760299375) (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 + (592850496514352797249617668046180825644478772726677977498429174157177060950442517116369446717315117702066369008724760299375 : Int) * 1) * (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) = (2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132 : Int) * 1 * 2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH1)) = N3.frac (2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132) (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132 : Int) * 2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 = (2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132 : Int) * 2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082F00LogY ^ 2) * q11EdgeS000G011082F00LogH1)) = q11EdgeS000G011082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 0 5 q11EdgeS000G011082F00LogH1 q11EdgeS000G011082F00LogH0 q11EdgeS000G011082F00LogH1_exact hBridge32
theorem q11EdgeS000G011082F00LogP0_exact : (q11EdgeS000G011082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F00LogP0 := by
  have hBridge1 : q11EdgeS000G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082F00LogP1_exact : (q11EdgeS000G011082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F00LogP1 := by
  have hBridge1 : q11EdgeS000G011082F00LogP1 = N3.frac (3764375642718887805625) (5109307633621284555129529) := rfl
  have hBridge2 : q11EdgeS000G011082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt4 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge8 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge10 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3764375642718887805625 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 1 * 5109307633621284555129529 := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogP0 * (q11EdgeS000G011082F00LogY ^ 2)) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3764375642718887805625 : Int) * 5109307633621284555129529 = (3764375642718887805625 : Int) * 5109307633621284555129529 := rfl
  have hBridge19 : (q11EdgeS000G011082F00LogP0 * (q11EdgeS000G011082F00LogY ^ 2)) = q11EdgeS000G011082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 0 q11EdgeS000G011082F00LogP0 q11EdgeS000G011082F00LogP1 q11EdgeS000G011082F00LogP0_exact hBridge19
theorem q11EdgeS000G011082F00LogP2_exact : (q11EdgeS000G011082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F00LogP2 := by
  have hBridge1 : q11EdgeS000G011082F00LogP2 = N3.frac (14170523979495239654167960849576327781640625) (26105024494980730528962618145232210759265967761841) := rfl
  have hBridge2 : q11EdgeS000G011082F00LogP1 = N3.frac (3764375642718887805625) (5109307633621284555129529) := rfl
  have hBridge3 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt4 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge8 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge10 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge9.trans hBridge8
  have hInt11 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26105024494980730528962618145232210759265967761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3764375642718887805625 : Int) * (3764375642718887805625 : Int) * (26105024494980730528962618145232210759265967761841 : Int) = (14170523979495239654167960849576327781640625 : Int) * 5109307633621284555129529 * 5109307633621284555129529 := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogP1 * (q11EdgeS000G011082F00LogY ^ 2)) = N3.frac (14170523979495239654167960849576327781640625) (26105024494980730528962618145232210759265967761841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26105024494980730528962618145232210759265967761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26105024494980730528962618145232210759265967761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14170523979495239654167960849576327781640625 : Int) * 26105024494980730528962618145232210759265967761841 = (14170523979495239654167960849576327781640625 : Int) * 26105024494980730528962618145232210759265967761841 := rfl
  have hBridge19 : (q11EdgeS000G011082F00LogP1 * (q11EdgeS000G011082F00LogY ^ 2)) = q11EdgeS000G011082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 1 q11EdgeS000G011082F00LogP1 q11EdgeS000G011082F00LogP2 q11EdgeS000G011082F00LogP1_exact hBridge19
theorem q11EdgeS000G011082F00LogP3_exact : (q11EdgeS000G011082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F00LogP3 := by
  have hBridge1 : q11EdgeS000G011082F00LogP3 = N3.frac (53343175312975804497278150929073043581348700537545603068603515625) (133378600928075665209554393079171050860463852961676699367349693203978502889) := rfl
  have hBridge2 : q11EdgeS000G011082F00LogP2 = N3.frac (14170523979495239654167960849576327781640625) (26105024494980730528962618145232210759265967761841) := rfl
  have hBridge3 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt4 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge8 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge10 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge9.trans hBridge8
  have hInt11 : (26105024494980730528962618145232210759265967761841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133378600928075665209554393079171050860463852961676699367349693203978502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14170523979495239654167960849576327781640625 : Int) * (3764375642718887805625 : Int) * (133378600928075665209554393079171050860463852961676699367349693203978502889 : Int) = (53343175312975804497278150929073043581348700537545603068603515625 : Int) * 26105024494980730528962618145232210759265967761841 * 5109307633621284555129529 := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogP2 * (q11EdgeS000G011082F00LogY ^ 2)) = N3.frac (53343175312975804497278150929073043581348700537545603068603515625) (133378600928075665209554393079171050860463852961676699367349693203978502889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133378600928075665209554393079171050860463852961676699367349693203978502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133378600928075665209554393079171050860463852961676699367349693203978502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53343175312975804497278150929073043581348700537545603068603515625 : Int) * 133378600928075665209554393079171050860463852961676699367349693203978502889 = (53343175312975804497278150929073043581348700537545603068603515625 : Int) * 133378600928075665209554393079171050860463852961676699367349693203978502889 := rfl
  have hBridge19 : (q11EdgeS000G011082F00LogP2 * (q11EdgeS000G011082F00LogY ^ 2)) = q11EdgeS000G011082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 2 q11EdgeS000G011082F00LogP2 q11EdgeS000G011082F00LogP3 q11EdgeS000G011082F00LogP2_exact hBridge19
theorem q11EdgeS000G011082F00LogP4_exact : (q11EdgeS000G011082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F00LogP4 := by
  have hBridge1 : q11EdgeS000G011082F00LogP4 = N3.frac (200803749853449603230722775339969531103092369127424733163032945687672053930816650390625) (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281) := rfl
  have hBridge2 : q11EdgeS000G011082F00LogP3 = N3.frac (53343175312975804497278150929073043581348700537545603068603515625) (133378600928075665209554393079171050860463852961676699367349693203978502889) := rfl
  have hBridge3 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt4 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge8 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge10 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge9.trans hBridge8
  have hInt11 : (133378600928075665209554393079171050860463852961676699367349693203978502889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53343175312975804497278150929073043581348700537545603068603515625 : Int) * (3764375642718887805625 : Int) * (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 : Int) = (200803749853449603230722775339969531103092369127424733163032945687672053930816650390625 : Int) * 133378600928075665209554393079171050860463852961676699367349693203978502889 * 5109307633621284555129529 := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogP3 * (q11EdgeS000G011082F00LogY ^ 2)) = N3.frac (200803749853449603230722775339969531103092369127424733163032945687672053930816650390625) (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (200803749853449603230722775339969531103092369127424733163032945687672053930816650390625 : Int) * 681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 = (200803749853449603230722775339969531103092369127424733163032945687672053930816650390625 : Int) * 681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 := rfl
  have hBridge19 : (q11EdgeS000G011082F00LogP3 * (q11EdgeS000G011082F00LogY ^ 2)) = q11EdgeS000G011082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 3 q11EdgeS000G011082F00LogP3 q11EdgeS000G011082F00LogP4 q11EdgeS000G011082F00LogP3_exact hBridge19
theorem q11EdgeS000G011082F00LogP5_exact : (q11EdgeS000G011082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F00LogP5 := by
  have hBridge1 : q11EdgeS000G011082F00LogP5 = N3.frac (755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625) (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649) := rfl
  have hBridge2 : q11EdgeS000G011082F00LogP4 = N3.frac (200803749853449603230722775339969531103092369127424733163032945687672053930816650390625) (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281) := rfl
  have hBridge3 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt4 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge8 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge10 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge9.trans hBridge8
  have hInt11 : (681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (200803749853449603230722775339969531103092369127424733163032945687672053930816650390625 : Int) * (3764375642718887805625 : Int) * (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 : Int) = (755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625 : Int) * 681472303883543944998127278553750719165415418941562015583631821097881247642653998544976710895709281 * 5109307633621284555129529 := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogP4 * (q11EdgeS000G011082F00LogY ^ 2)) = N3.frac (755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625) (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625 : Int) * 3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 = (755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625 : Int) * 3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 := rfl
  have hBridge19 : (q11EdgeS000G011082F00LogP4 * (q11EdgeS000G011082F00LogY ^ 2)) = q11EdgeS000G011082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 4 q11EdgeS000G011082F00LogP4 q11EdgeS000G011082F00LogP5 q11EdgeS000G011082F00LogP4_exact hBridge19
theorem q11EdgeS000G011082F00LogP6_exact : (q11EdgeS000G011082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F00LogP6 := by
  have hBridge1 : q11EdgeS000G011082F00LogP6 = N3.frac (2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625) (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321) := rfl
  have hBridge2 : q11EdgeS000G011082F00LogP5 = N3.frac (755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625) (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649) := rfl
  have hBridge3 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hInt4 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge8 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge10 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge9.trans hBridge8
  have hInt11 : (3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (755900744914942123169715122147480778453502864788412718600967698021105539196266921363459972519779205322265625 : Int) * (3764375642718887805625 : Int) * (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 : Int) = (2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625 : Int) * 3481851644333674838421246672761033295952386877015419454014339035053956446279344339683318951417573529453978553441065282458649 * 5109307633621284555129529 := rfl
  have hBridge15 : (q11EdgeS000G011082F00LogP5 * (q11EdgeS000G011082F00LogY ^ 2)) = N3.frac (2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625) (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625 : Int) * 17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 = (2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625 : Int) * 17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 := rfl
  have hBridge19 : (q11EdgeS000G011082F00LogP5 * (q11EdgeS000G011082F00LogY ^ 2)) = q11EdgeS000G011082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00LogY ^ 2) 5 q11EdgeS000G011082F00LogP5 q11EdgeS000G011082F00LogP6 q11EdgeS000G011082F00LogP5_exact hBridge19
def q11EdgeS000G011082F00LogPositive : QI := ⟨((36657405519 : Rat) / 17179869184), ((1173036976609 : Rat) / 549755813888)⟩
theorem q11EdgeS000G011082F00LogPositive_exact : logPos q11EdgeS000G011082F00LogArgument q11EdgeS000G011082F00LogK = q11EdgeS000G011082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082F00LogArgument q11EdgeS000G011082F00LogK q11EdgeS000G011082F00LogDown q11EdgeS000G011082F00LogUp q11EdgeS000G011082F00LogY q11EdgeS000G011082F00LogH0 q11EdgeS000G011082F00LogP6 q11EdgeS000G011082F00LogPositive
    q11EdgeS000G011082F00LogDown_exact q11EdgeS000G011082F00LogUp_exact q11EdgeS000G011082F00LogY_exact q11EdgeS000G011082F00LogH0_exact q11EdgeS000G011082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F00LogDown = N3.frac (1160866135701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082F00LogUp = N3.frac (580433067851) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082F00LogY = N3.frac (61354507925) (2260377763477) := rfl
  have hBridge7 : q11EdgeS000G011082F00LogH0 = N3.frac (2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132) (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757) := rfl
  have hBridge8 : q11EdgeS000G011082F00LogP6 = N3.frac (2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625) (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160866135701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160866135700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260377763477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260377763476 rfl
  have hInt15 : (0 : Int) * 2260377763477 ≤ (61354507925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61354507925 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G011082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61354507925 : Int) * (2413516040019751015823173561891442254920648584544412359609435380466548994332536069917656402779095771029309203903666965504143132 : Int) * (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 : Int) = (148080089004506430856849702701718971819208803826570180632125052955610270470176364387111203861737023507951736958182975771584651412628321100 : Int) * 2260377763477 * 2412923189523236663025923944223396074095004105771685681631936951292391817271585627400540033332378455911607137534658240743843757 := rfl
  have hBridge21 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0) = N3.frac (148080089004506430856849702701718971819208803826570180632125052955610270470176364387111203861737023507951736958182975771584651412628321100) (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (148080089004506430856849702701718971819208803826570180632125052955610270470176364387111203861737023507951736958182975771584651412628321100 : Int) * (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 : Int) = (296160178009012861713699405403437943638417607653140361264250105911220540940352728774222407723474047015903473916365951543169302825256642200 : Int) * 1 * 5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) = N3.frac (296160178009012861713699405403437943638417607653140361264250105911220540940352728774222407723474047015903473916365951543169302825256642200) (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40211784035338917456019142301316753444645396940421184715355770616826596015438323802871377662470555820876647326616669949173985147794901991676929661617811962118117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61354507925 : Int) * (2845494352470871318082045058090386347690545908231025777306876219261351582093603672120274902686198376435520353827536106109619140625 : Int) * (40211784035338917456019142301316753444645396940421184715355770616826596015438323802871377662470555820876647326616669949173985147794901991676929661617811962118117 : Int) = (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125 : Int) * 2260377763477 * 17789851185530866700762583499655938313754113128195940738957936246669606095296258537566874099553401453007337355199494603568096693354755794837781346321 := rfl
  have hBridge31 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) = N3.frac (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125) (40211784035338917456019142301316753444645396940421184715355770616826596015438323802871377662470555820876647326616669949173985147794901991676929661617811962118117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260377763477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61354507925 : Int) * (61354507925 : Int) * (5109307633621284555129529 : Int) = (3764375642718887805625 : Int) * 2260377763477 * 2260377763477 := rfl
  have hBridge36 : (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) = N3.frac (3764375642718887805625) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G011082F00LogY ^ 2) = (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogY) := pow_two q11EdgeS000G011082F00LogY
  have hBridge38 : (q11EdgeS000G011082F00LogY ^ 2) = N3.frac (3764375642718887805625) (5109307633621284555129529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109307633621284555129529 - (3764375642718887805625 : Int) * 1) * (5109307633621284555129529 : Int) = (5105543257978565667323904 : Int) * 1 * 5109307633621284555129529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2)) = N3.frac (5105543257978565667323904) (5109307633621284555129529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40211784035338917456019142301316753444645396940421184715355770616826596015438323802871377662470555820876647326616669949173985147794901991676929661617811962118117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109307633621284555129529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40182157269595392417957174905069300147289149322515806230121269580742232011574172667878292064968559072005067504877597551532835591119845838343108562965378988244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105543257978565667323904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125 : Int) * 5109307633621284555129529 * (40182157269595392417957174905069300147289149322515806230121269580742232011574172667878292064968559072005067504877597551532835591119845838343108562965378988244992 : Int) = (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125 : Int) * 40211784035338917456019142301316753444645396940421184715355770616826596015438323802871377662470555820876647326616669949173985147794901991676929661617811962118117 * (5105543257978565667323904 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))) = N3.frac (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125) (40182157269595392417957174905069300147289149322515806230121269580742232011574172667878292064968559072005067504877597551532835591119845838343108562965378988244992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40182157269595392417957174905069300147289149322515806230121269580742232011574172667878292064968559072005067504877597551532835591119845838343108562965378988244992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125 : Int) * (20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 : Int) = (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125 : Int) * 1 * 40182157269595392417957174905069300147289149322515806230121269580742232011574172667878292064968559072005067504877597551532835591119845838343108562965378988244992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2)))) = N3.frac (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125) (20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G011082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G011082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G011082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G011082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((580433067851 : Int) * 1099511627776 - (1160866135701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G011082F00LogUp - q11EdgeS000G011082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160866135701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160866135701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160866135701 : Int) = (1 : Int) * 1099511627776 * (1160866135701 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G011082F00LogUp - q11EdgeS000G011082F00LogDown) / q11EdgeS000G011082F00LogDown) = N3.frac (1) (1160866135701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((296160178009012861713699405403437943638417607653140361264250105911220540940352728774222407723474047015903473916365951543169302825256642200 : Int) * 20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 - (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125 : Int) * 5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089) * (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) = (84003255561980415740824113315388542899480591660438349025259191999359384498508315368168831154012383785106849108781924705261347059269392998120733203699702090450975 : Int) * 5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 * 20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) = N3.frac (84003255561980415740824113315388542899480591660438349025259191999359384498508315368168831154012383785106849108781924705261347059269392998120733203699702090450975) (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G011082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((84003255561980415740824113315388542899480591660438349025259191999359384498508315368168831154012383785106849108781924705261347059269392998120733203699702090450975 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192) * (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 : Int) = (1574004396152152819290595085833232550360297153916522679945233909593168887169373922592912823694273821624294312189441771047158080309635152889227171486015007949976648327348407801771 : Int) * 1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) + ((q11EdgeS000G011082F00LogK : Rat) * L2.lo)) = N3.frac (1574004396152152819290595085833232550360297153916522679945233909593168887169373922592912823694273821624294312189441771047158080309635152889227171486015007949976648327348407801771) (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((296160178009012861713699405403437943638417607653140361264250105911220540940352728774222407723474047015903473916365951543169302825256642200 : Int) * 20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 + (174583905799216817616920029316813694535691404374136793784654022151664633289773294592912508070038962075135266800410368105526268482208251953125 : Int) * 5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089) * (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) = (84003255561980415767710034808467932812486276175227657983755668272976450741345034779525184680637471152415375351567924864832178146532589686371778549959772891232225 : Int) * 5454117922576323086292706664315182511620407557423335228239421905457770500610322380765130529805844645542417190745260733786116988303989063089 * 20091078634797696208978587452534650073644574661257903115060634790371116005787086333939146032484279536002533752438798775766417795559922919171554281482689494122496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) = N3.frac (84003255561980415767710034808467932812486276175227657983755668272976450741345034779525184680637471152415375351567924864832178146532589686371778549959772891232225) (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160866135701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((84003255561980415767710034808467932812486276175227657983755668272976450741345034779525184680637471152415375351567924864832178146532589686371778549959772891232225 : Int) * 1160866135701 + (1 : Int) * 1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192) * (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) = (84003255563313052673295401149847173260859180516485942950174126830560551021772391406537160227824847228230472580781017502132179638079858506202997609575570124290017 : Int) * 1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 * 1160866135701 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) + ((q11EdgeS000G011082F00LogUp - q11EdgeS000G011082F00LogDown) / q11EdgeS000G011082F00LogDown)) = N3.frac (84003255563313052673295401149847173260859180516485942950174126830560551021772391406537160227824847228230472580781017502132179638079858506202997609575570124290017) (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G011082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((84003255563313052673295401149847173260859180516485942950174126830560551021772391406537160227824847228230472580781017502132179638079858506202997609575570124290017 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192) * (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 : Int) = (1574004396152788270100604244444099525279450673812831148807732589506666689018187495798357186750051028229377570916278433992756405026023773277870582605786111917723226085671362586709 : Int) * 1547013054879422608091351233845168055670632248916858539859668878858575932445605647713314244501289524272195098937787505734014170258114064776209679674167091047432192 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) + ((q11EdgeS000G011082F00LogUp - q11EdgeS000G011082F00LogDown) / q11EdgeS000G011082F00LogDown)) + ((q11EdgeS000G011082F00LogK : Rat) * L2.hi)) = N3.frac (1574004396152788270100604244444099525279450673812831148807732589506666689018187495798357186750051028229377570916278433992756405026023773277870582605786111917723226085671362586709) (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346073953216 : Int) * 737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 ≤ (1574004396152152819290595085833232550360297153916522679945233909593168887169373922592912823694273821624294312189441771047158080309635152889227171486015007949976648327348407801771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 636836129944176547131843383757464357390816278463957965740607607083429909844119125408062358743637103333914824762707383519843163584233637426752932253404230055555560007090145591296 rfl
  have hInt114 : (1574004396152152819290595085833232550360297153916522679945233909593168887169373922592912823694273821624294312189441771047158080309635152889227171486015007949976648327348407801771 : Int) * 1099511627776 < ((2346073953216 : Int)+1) * 737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100837178847662388763767060237614709682353548480802614255343510841534962728591697514317251557041876669535139254105658994010944395595227994642216822183562840444439992909854408703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) + ((q11EdgeS000G011082F00LogK : Rat) * L2.lo))) = N3.frac (2346073953216) 1099511627776 := root129_rdn_cert (2346073953216 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346073953218 : Int)-1) * 737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 < (1574004396152788270100604244444099525279450673812831148807732589506666689018187495798357186750051028229377570916278433992756405026023773277870582605786111917723226085671362586709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 597848375637085308938747495721837951547773783939332060085819473745379166752477991346796663596310722081201471336571284181054603324663476722063203283388350866584707500318532829183 rfl
  have hInt118 : (1574004396152788270100604244444099525279450673812831148807732589506666689018187495798357186750051028229377570916278433992756405026023773277870582605786111917723226085671362586709 : Int) * 1099511627776 ≤ (2346073953218 : Int) * 737673308791838935895610443995079067073169826944760579995951117924964872572710822922379610300678980003449964016813042513854107979828865421395149075587792896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139824933154753626956862948273241115525396043005428519910131644179585705820232831575582946704368257922248492680241758332799504655165388699331945792199442029415292499681467170816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) + ((q11EdgeS000G011082F00LogUp - q11EdgeS000G011082F00LogDown) / q11EdgeS000G011082F00LogDown)) + ((q11EdgeS000G011082F00LogK : Rat) * L2.hi))) = N3.frac (2346073953218) 1099511627776 := root129_rup_cert (2346073953218 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G011082F00LogPositive.lo = N3.frac (36657405519) (17179869184) := rfl
  have hBridge121 : q11EdgeS000G011082F00LogPositive.hi = N3.frac (1173036976609) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346073953216 : Int) * 17179869184 = (36657405519 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) + ((q11EdgeS000G011082F00LogK : Rat) * L2.lo))) = q11EdgeS000G011082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346073953218 : Int) * 549755813888 = (1173036976609 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082F00LogY * q11EdgeS000G011082F00LogP6) / ((1 : Rat) - (q11EdgeS000G011082F00LogY ^ 2))))) + ((q11EdgeS000G011082F00LogUp - q11EdgeS000G011082F00LogDown) / q11EdgeS000G011082F00LogDown)) + ((q11EdgeS000G011082F00LogK : Rat) * L2.hi))) = q11EdgeS000G011082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G011082F00LogValue : QI := ⟨((36657405519 : Rat) / 17179869184), ((1173036976609 : Rat) / 549755813888)⟩
theorem q11EdgeS000G011082F00LogValue_exact : logI q11EdgeS000G011082F00LogArgument = q11EdgeS000G011082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082F00LogArgument q11EdgeS000G011082F00LogK q11EdgeS000G011082F00LogPositive q11EdgeS000G011082F00LogValue q11EdgeS000G011082F00LogK_exact q11EdgeS000G011082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F00LogArgument = N3.frac (13199573699760686341217632306331412515480361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (13199573699760686341217632306331412515480361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13199573699760686341217632306331412515480360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F00LogPositive.lo = N3.frac (36657405519) (17179869184) := rfl
  have hBridge10 : q11EdgeS000G011082F00LogPositive.hi = N3.frac (1173036976609) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G011082F00LogValue.lo = N3.frac (36657405519) (17179869184) := rfl
  have hBridge12 : q11EdgeS000G011082F00LogValue.hi = N3.frac (1173036976609) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36657405519 : Int) * 17179869184 = (36657405519 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS000G011082F00LogPositive.lo = q11EdgeS000G011082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1173036976609 : Int) * 549755813888 = (1173036976609 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G011082F00LogPositive.hi = q11EdgeS000G011082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082F00AtanMagnitude : Rat := ((1211011339831252205423 : Rat) / 8416339675000000000)
def q11EdgeS000G011082F00AtanReduced : Rat := ((8416339675000000000 : Rat) / 1211011339831252205423)
def q11EdgeS000G011082F00AtanRatio : Rat := ((8416339675000000000 : Rat) / 1211011339831252205423)
def q11EdgeS000G011082F00AtanDown : Rat := ((3820717045 : Rat) / 549755813888)
def q11EdgeS000G011082F00AtanUp : Rat := ((7641434091 : Rat) / 1099511627776)
def q11EdgeS000G011082F00AtanIndex : Nat := 0
theorem q11EdgeS000G011082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082F00AtanArgument = q11EdgeS000G011082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082F00AtanArgument = N3.frac (1211011339831252205423) (8416339675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (0 : Int) * 8416339675000000000 ≤ (1211011339831252205423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211011339831252205423 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082F00AtanMagnitude = N3.frac (1211011339831252205423) (8416339675000000000) := rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211011339831252205423 : Int) * 8416339675000000000 = (1211011339831252205423 : Int) * 8416339675000000000 := rfl
  have hBridge11 : q11EdgeS000G011082F00AtanArgument = q11EdgeS000G011082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082F00AtanMagnitude = q11EdgeS000G011082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G011082F00AtanMagnitude = N3.frac (1211011339831252205423) (8416339675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (1 : Int) * 8416339675000000000 < (1211011339831252205423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202595000156252205422 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8416339675000000000 * (1211011339831252205423 : Int) = (8416339675000000000 : Int) * 1 * (1211011339831252205423 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082F00AtanMagnitude) = N3.frac (8416339675000000000) (1211011339831252205423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082F00AtanReduced = N3.frac (8416339675000000000) (1211011339831252205423) := rfl
  have hInt14 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8416339675000000000 : Int) * 1211011339831252205423 = (8416339675000000000 : Int) * 1211011339831252205423 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082F00AtanMagnitude) = q11EdgeS000G011082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082F00AtanIndex_exact : atIdx q11EdgeS000G011082F00AtanReduced = q11EdgeS000G011082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G011082F00AtanReduced = N3.frac (8416339675000000000) (1211011339831252205423) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1211011339831252205423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211011339831252205422 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8416339675000000000 : Int) * 8 < (1 : Int) * 1211011339831252205423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1143680622431252205422 rfl
  have hBridge13 : q11EdgeS000G011082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082F00AtanIndex]
theorem q11EdgeS000G011082F00AtanRatio_exact : (q11EdgeS000G011082F00AtanReduced - (q11EdgeS000G011082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082F00AtanReduced * ((q11EdgeS000G011082F00AtanIndex : Rat) / 4)) = q11EdgeS000G011082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G011082F00AtanReduced = N3.frac (8416339675000000000) (1211011339831252205423) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8416339675000000000 : Int) * 1 - (0 : Int) * 1211011339831252205423) * (1211011339831252205423 : Int) = (8416339675000000000 : Int) * 1211011339831252205423 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082F00AtanReduced - ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8416339675000000000) (1211011339831252205423) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8416339675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1211011339831252205423 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082F00AtanReduced * ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082F00AtanReduced * ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8416339675000000000 : Int) * 1 * (1211011339831252205423 : Int) = (8416339675000000000 : Int) * 1211011339831252205423 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F00AtanReduced - ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F00AtanReduced * ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8416339675000000000) (1211011339831252205423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082F00AtanRatio = N3.frac (8416339675000000000) (1211011339831252205423) := rfl
  have hInt35 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1211011339831252205423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8416339675000000000 : Int) * 1211011339831252205423 = (8416339675000000000 : Int) * 1211011339831252205423 := rfl
  have hBridge38 : ((q11EdgeS000G011082F00AtanReduced - ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082F00AtanReduced * ((q11EdgeS000G011082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082F00AtanDown_exact : rdn q11EdgeS000G011082F00AtanRatio = q11EdgeS000G011082F00AtanDown := by
  have hBridge1 : q11EdgeS000G011082F00AtanRatio = N3.frac (8416339675000000000) (1211011339831252205423) := rfl
  have hInt2 : 0 < (1211011339831252205423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (7641434090 : Int) * 1211011339831252205423 ≤ (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 411875362893004929930 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 < ((7641434090 : Int)+1) * 1211011339831252205423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 799135976938247275492 rfl
  have hBridge5 : (rdn q11EdgeS000G011082F00AtanRatio) = N3.frac (7641434090) 1099511627776 := root129_rdn_cert (7641434090 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7641434090 : Int) * 549755813888 = (3820717045 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082F00AtanRatio) = q11EdgeS000G011082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082F00AtanUp_exact : rup q11EdgeS000G011082F00AtanRatio = q11EdgeS000G011082F00AtanUp := by
  have hBridge1 : q11EdgeS000G011082F00AtanRatio = N3.frac (8416339675000000000) (1211011339831252205423) := rfl
  have hInt2 : 0 < (1211011339831252205423 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((7641434091 : Int)-1) * 1211011339831252205423 < (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411875362893004929929 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 ≤ (7641434091 : Int) * 1211011339831252205423 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 799135976938247275493 rfl
  have hBridge5 : (rup q11EdgeS000G011082F00AtanRatio) = N3.frac (7641434091) 1099511627776 := root129_rup_cert (7641434091 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082F00AtanUp = N3.frac (7641434091) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7641434091 : Int) * 1099511627776 = (7641434091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082F00AtanRatio) = q11EdgeS000G011082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082F00AtanH0 : Rat := ((1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS000G011082F00AtanH1 : Rat := ((1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191 : Rat) / (693 * 2 ^ 312))
def q11EdgeS000G011082F00AtanH2 : Rat := ((19130980851990854409759962500674138451249132565569250184343805076119178637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G011082F00AtanH3 : Rat := ((9042701675174169943945753237070190802613680685839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G011082F00AtanH4 : Rat := ((3324414623031588648653759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G011082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082F00AtanP1 : Rat := ((14597878737953532025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G011082F00AtanP2 : Rat := ((213098063647995804915501328172700600625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G011082F00AtanP3 : Rat := ((3110779692426146441395049247280108097073521164057672515625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G011082F00AtanP4 : Rat := ((45410784730525271139136986603148110207064813742538397466995757456235750390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G011082F00AtanP5 : Rat := ((662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G011082F00AtanP6 : Rat := ((9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G011082F00AtanH6_exact : hsum (-q11EdgeS000G011082F00AtanDown ^ 2) 6 0 = q11EdgeS000G011082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge8 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (-14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082F00AtanH5_exact : hsum (-q11EdgeS000G011082F00AtanDown ^ 2) 5 1 = q11EdgeS000G011082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge8 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (-14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14597878737953532025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH6)) = q11EdgeS000G011082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F00AtanDown ^ 2) 5 0 q11EdgeS000G011082F00AtanH6 q11EdgeS000G011082F00AtanH5 q11EdgeS000G011082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bb6b5c051fcaac85 : q11EdgeS000G011082F00AtanH4 = N3.frac (3324414623031588648653759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanH4_exact : hsum (-q11EdgeS000G011082F00AtanDown ^ 2) 4 2 = q11EdgeS000G011082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge8 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (-14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F00AtanH4 = N3.frac (3324414623031588648653759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb6b5c051fcaac85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14597878737953532025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-14597878737953532025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH5) = N3.frac (-14597878737953532025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-14597878737953532025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324414623031588648653759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH5)) = N3.frac (3324414623031588648653759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324414623031588648653759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324414623031588648653759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH5)) = q11EdgeS000G011082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F00AtanDown ^ 2) 4 1 q11EdgeS000G011082F00AtanH5 q11EdgeS000G011082F00AtanH4 q11EdgeS000G011082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9bf3a4b3e7ad2283 : q11EdgeS000G011082F00AtanH3 = N3.frac (9042701675174169943945753237070190802613680685839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanH3_exact : hsum (-q11EdgeS000G011082F00AtanDown ^ 2) 3 3 = q11EdgeS000G011082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge8 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (-14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F00AtanH3 = N3.frac (9042701675174169943945753237070190802613680685839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9bf3a4b3e7ad2283
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F00AtanH4 = N3.frac (3324414623031588648653759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bb6b5c051fcaac85
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14597878737953532025 : Int) * (3324414623031588648653759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-48529401541694634220952194544340215343131975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH4) = N3.frac (-48529401541694634220952194544340215343131975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-48529401541694634220952194544340215343131975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042701675174169943945753237070190802613680685839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH4)) = N3.frac (9042701675174169943945753237070190802613680685839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042701675174169943945753237070190802613680685839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042701675174169943945753237070190802613680685839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH4)) = q11EdgeS000G011082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F00AtanDown ^ 2) 3 2 q11EdgeS000G011082F00AtanH4 q11EdgeS000G011082F00AtanH3 q11EdgeS000G011082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7c3b39828e241cee : q11EdgeS000G011082F00AtanH2 = N3.frac (19130980851990854409759962500674138451249132565569250184343805076119178637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanH2_exact : hsum (-q11EdgeS000G011082F00AtanDown ^ 2) 2 4 = q11EdgeS000G011082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge8 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (-14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F00AtanH2 = N3.frac (19130980851990854409759962500674138451249132565569250184343805076119178637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c3b39828e241cee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F00AtanH3 = N3.frac (9042701675174169943945753237070190802613680685839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9bf3a4b3e7ad2283
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14597878737953532025 : Int) * (9042701675174169943945753237070190802613680685839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-132004262517681801836149911555220589068301057412269313342414450493975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH3) = N3.frac (-132004262517681801836149911555220589068301057412269313342414450493975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-132004262517681801836149911555220589068301057412269313342414450493975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130980851990854409759962500674138451249132565569250184343805076119178637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH3)) = N3.frac (19130980851990854409759962500674138451249132565569250184343805076119178637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130980851990854409759962500674138451249132565569250184343805076119178637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130980851990854409759962500674138451249132565569250184343805076119178637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH3)) = q11EdgeS000G011082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F00AtanDown ^ 2) 2 3 q11EdgeS000G011082F00AtanH3 q11EdgeS000G011082F00AtanH2 q11EdgeS000G011082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fd4ecf730dca4165 : q11EdgeS000G011082F00AtanH1 = N3.frac (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanH1_exact : hsum (-q11EdgeS000G011082F00AtanDown ^ 2) 1 5 = q11EdgeS000G011082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge8 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (-14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F00AtanH1 = N3.frac (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd4ecf730dca4165
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F00AtanH2 = N3.frac (19130980851990854409759962500674138451249132565569250184343805076119178637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7c3b39828e241cee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14597878737953532025 : Int) * (19130980851990854409759962500674138451249132565569250184343805076119178637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-55854347723094688123746541309865390134095139694233512944361290964872359210680828203215069985 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH2) = N3.frac (-55854347723094688123746541309865390134095139694233512944361290964872359210680828203215069985) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-55854347723094688123746541309865390134095139694233512944361290964872359210680828203215069985 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH2)) = N3.frac (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH2)) = q11EdgeS000G011082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F00AtanDown ^ 2) 1 4 q11EdgeS000G011082F00AtanH2 q11EdgeS000G011082F00AtanH1 q11EdgeS000G011082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3a7651a0f2f1988 : q11EdgeS000G011082F00AtanH0 = N3.frac (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanH0_exact : hsum (-q11EdgeS000G011082F00AtanDown ^ 2) 0 6 = q11EdgeS000G011082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge8 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (-14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082F00AtanH0 = N3.frac (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3a7651a0f2f1988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082F00AtanH1 = N3.frac (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fd4ecf730dca4165
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14597878737953532025 : Int) * (1927338697596535612473009121135121925520900063705566664368956464517366208325664190481578980564191 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-28135056594479519393363099071371457305583487797333280055895403081504981544507610505924702025584025793041575686716775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH1) = N3.frac (-28135056594479519393363099071371457305583487797333280055895403081504981544507610505924702025584025793041575686716775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-28135056594479519393363099071371457305583487797333280055895403081504981544507610505924702025584025793041575686716775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH1)) = N3.frac (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082F00AtanDown ^ 2)) * q11EdgeS000G011082F00AtanH1)) = q11EdgeS000G011082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082F00AtanDown ^ 2) 0 5 q11EdgeS000G011082F00AtanH1 q11EdgeS000G011082F00AtanH0 q11EdgeS000G011082F00AtanH1_exact hBridge33
theorem q11EdgeS000G011082F00AtanP0_exact : (q11EdgeS000G011082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6dab4ac022fea3bb : q11EdgeS000G011082F00AtanP1 = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanP1_exact : (q11EdgeS000G011082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G011082F00AtanP1 = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6dab4ac022fea3bb
  have hBridge2 : q11EdgeS000G011082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge10 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14597878737953532025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00AtanP0 * (q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14597878737953532025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (14597878737953532025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F00AtanP0 * (q11EdgeS000G011082F00AtanDown ^ 2)) = q11EdgeS000G011082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00AtanDown ^ 2) 0 q11EdgeS000G011082F00AtanP0 q11EdgeS000G011082F00AtanP1 q11EdgeS000G011082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7c68ec3ba0dc5567 : q11EdgeS000G011082F00AtanP2 = N3.frac (213098063647995804915501328172700600625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanP2_exact : (q11EdgeS000G011082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G011082F00AtanP2 = N3.frac (213098063647995804915501328172700600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7c68ec3ba0dc5567
  have hBridge2 : q11EdgeS000G011082F00AtanP1 = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6dab4ac022fea3bb
  have hBridge3 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge10 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14597878737953532025 : Int) * (14597878737953532025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (213098063647995804915501328172700600625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00AtanP1 * (q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (213098063647995804915501328172700600625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213098063647995804915501328172700600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (213098063647995804915501328172700600625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F00AtanP1 * (q11EdgeS000G011082F00AtanDown ^ 2)) = q11EdgeS000G011082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00AtanDown ^ 2) 1 q11EdgeS000G011082F00AtanP1 q11EdgeS000G011082F00AtanP2 q11EdgeS000G011082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ae44996f81e6222f : q11EdgeS000G011082F00AtanP3 = N3.frac (3110779692426146441395049247280108097073521164057672515625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanP3_exact : (q11EdgeS000G011082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G011082F00AtanP3 = N3.frac (3110779692426146441395049247280108097073521164057672515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae44996f81e6222f
  have hBridge2 : q11EdgeS000G011082F00AtanP2 = N3.frac (213098063647995804915501328172700600625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7c68ec3ba0dc5567
  have hBridge3 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge10 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213098063647995804915501328172700600625 : Int) * (14597878737953532025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3110779692426146441395049247280108097073521164057672515625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00AtanP2 * (q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (3110779692426146441395049247280108097073521164057672515625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3110779692426146441395049247280108097073521164057672515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3110779692426146441395049247280108097073521164057672515625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F00AtanP2 * (q11EdgeS000G011082F00AtanDown ^ 2)) = q11EdgeS000G011082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00AtanDown ^ 2) 2 q11EdgeS000G011082F00AtanP2 q11EdgeS000G011082F00AtanP3 q11EdgeS000G011082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3f481ad6a77ee75b : q11EdgeS000G011082F00AtanP4 = N3.frac (45410784730525271139136986603148110207064813742538397466995757456235750390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanP4_exact : (q11EdgeS000G011082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G011082F00AtanP4 = N3.frac (45410784730525271139136986603148110207064813742538397466995757456235750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f481ad6a77ee75b
  have hBridge2 : q11EdgeS000G011082F00AtanP3 = N3.frac (3110779692426146441395049247280108097073521164057672515625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ae44996f81e6222f
  have hBridge3 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge10 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3110779692426146441395049247280108097073521164057672515625 : Int) * (14597878737953532025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (45410784730525271139136986603148110207064813742538397466995757456235750390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00AtanP3 * (q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (45410784730525271139136986603148110207064813742538397466995757456235750390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45410784730525271139136986603148110207064813742538397466995757456235750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (45410784730525271139136986603148110207064813742538397466995757456235750390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F00AtanP3 * (q11EdgeS000G011082F00AtanDown ^ 2)) = q11EdgeS000G011082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00AtanDown ^ 2) 3 q11EdgeS000G011082F00AtanP3 q11EdgeS000G011082F00AtanP4 q11EdgeS000G011082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_741f8bf0e5a3bdc5 : q11EdgeS000G011082F00AtanP5 = N3.frac (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanP5_exact : (q11EdgeS000G011082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G011082F00AtanP5 = N3.frac (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_741f8bf0e5a3bdc5
  have hBridge2 : q11EdgeS000G011082F00AtanP4 = N3.frac (45410784730525271139136986603148110207064813742538397466995757456235750390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3f481ad6a77ee75b
  have hBridge3 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge10 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45410784730525271139136986603148110207064813742538397466995757456235750390625 : Int) * (14597878737953532025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00AtanP4 * (q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F00AtanP4 * (q11EdgeS000G011082F00AtanDown ^ 2)) = q11EdgeS000G011082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00AtanDown ^ 2) 4 q11EdgeS000G011082F00AtanP4 q11EdgeS000G011082F00AtanP5 q11EdgeS000G011082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ced28bb5fd03e7a : q11EdgeS000G011082F00AtanP6 = N3.frac (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanP6_exact : (q11EdgeS000G011082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G011082F00AtanP6 = N3.frac (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ced28bb5fd03e7a
  have hBridge2 : q11EdgeS000G011082F00AtanP5 = N3.frac (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_741f8bf0e5a3bdc5
  have hBridge3 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3820717045 : Int) * (3820717045 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (14597878737953532025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082F00AtanDown ^ 2) = (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanDown) := pow_two q11EdgeS000G011082F00AtanDown
  have hBridge10 : (q11EdgeS000G011082F00AtanDown ^ 2) = N3.frac (14597878737953532025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (662901128891519767924104426367325002841541800613732345943682493816552403960197455587992197265625 : Int) * (14597878737953532025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082F00AtanP5 * (q11EdgeS000G011082F00AtanDown ^ 2)) = N3.frac (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082F00AtanP5 * (q11EdgeS000G011082F00AtanDown ^ 2)) = q11EdgeS000G011082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082F00AtanDown ^ 2) 5 q11EdgeS000G011082F00AtanP5 q11EdgeS000G011082F00AtanP6 q11EdgeS000G011082F00AtanP5_exact hBridge19
def q11EdgeS000G011082F00AtanSeries : QI := ⟨((26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Rat) / (9009 * 2 ^ 507)), ((26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G011082F00AtanShifted : QI := ⟨((26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Rat) / (9009 * 2 ^ 507)), ((26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS000G011082F00AtanPositive : QI := ⟨((562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471 : Rat) / (859165191650390625 * 2 ^ 507)), ((562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G011082F00AtanValue : QI := ⟨((214933439389 : Rat) / 137438953472), ((859733757557 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_737b5412f39e0be4 : q11EdgeS000G011082F00AtanSeries.lo = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a466b7b9f829f04 : q11EdgeS000G011082F00AtanSeries.hi = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanSeries_exact : atser q11EdgeS000G011082F00AtanRatio = q11EdgeS000G011082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082F00AtanRatio q11EdgeS000G011082F00AtanDown q11EdgeS000G011082F00AtanUp q11EdgeS000G011082F00AtanH0 q11EdgeS000G011082F00AtanP6 q11EdgeS000G011082F00AtanSeries
    q11EdgeS000G011082F00AtanDown_exact q11EdgeS000G011082F00AtanUp_exact q11EdgeS000G011082F00AtanH0_exact q11EdgeS000G011082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F00AtanDown = N3.frac (3820717045) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082F00AtanUp = N3.frac (7641434091) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082F00AtanH0 = N3.frac (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b3a7651a0f2f1988
  have hBridge7 : q11EdgeS000G011082F00AtanP6 = N3.frac (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3ced28bb5fd03e7a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (3820717045 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3820717045 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (3820717045 : Int) * (1747529643765893462503606623422498188025591012635886157336786813662024747027899777426939612234630194475262523050401186457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (6676816296579127141841598200085235063470990478176740620016213184489736820181309770166814418650542123303300352668373207184483059565 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanH0) = N3.frac (6676816296579127141841598200085235063470990478176740620016213184489736820181309770166814418650542123303300352668373207184483059565) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3820717045 : Int) * (9676950294810910255601175485071357150534506435268523070321769322599464420702748223516238228212442494058515869140625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (36972888935001819865540717897848277306329819597892635246754117685413877420050041015931961232811878918131682808628575439453125 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanP6) = N3.frac (36972888935001819865540717897848277306329819597892635246754117685413877420050041015931961232811878918131682808628575439453125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36972888935001819865540717897848277306329819597892635246754117685413877420050041015931961232811878918131682808628575439453125 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (36972888935001819865540717897848277306329819597892635246754117685413877420050041015931961232811878918131682808628575439453125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanP6) / (13 : Rat)) = N3.frac (36972888935001819865540717897848277306329819597892635246754117685413877420050041015931961232811878918131682808628575439453125) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((6676816296579127141841598200085235063470990478176740620016213184489736820181309770166814418650542123303300352668373207184483059565 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (36972888935001819865540717897848277306329819597892635246754117685413877420050041015931961232811878918131682808628575439453125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanH0) - ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanP6) / (13 : Rat))) = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((6676816296579127141841598200085235063470990478176740620016213184489736820181309770166814418650542123303300352668373207184483059565 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (36972888935001819865540717897848277306329819597892635246754117685413877420050041015931961232811878918131682808628575439453125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (26233270744714261371933265599743328300422433066576836362743085381566278445126138787639222055741568152484440883971811723267377795442827385809302119280479305 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanH0) + ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanP6) / (13 : Rat))) = N3.frac (26233270744714261371933265599743328300422433066576836362743085381566278445126138787639222055741568152484440883971811723267377795442827385809302119280479305) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7641434091 : Int) * 549755813888 - (3820717045 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G011082F00AtanUp - q11EdgeS000G011082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((26233270744714261371933265599743328300422433066576836362743085381566278445126138787639222055741568152484440883971811723267377795442827385809302119280479305 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanH0) + ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F00AtanUp - q11EdgeS000G011082F00AtanDown)) = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082F00AtanSeries.lo = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_737b5412f39e0be4
  have hBridge52 : q11EdgeS000G011082F00AtanSeries.hi = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a466b7b9f829f04
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanH0) - ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanP6) / (13 : Rat))) = q11EdgeS000G011082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanH0) + ((q11EdgeS000G011082F00AtanDown * q11EdgeS000G011082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G011082F00AtanUp - q11EdgeS000G011082F00AtanDown)) = q11EdgeS000G011082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_59bb9b1fb65a7e2e : q11EdgeS000G011082F00AtanShifted.lo = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1a066d91ff3495b : q11EdgeS000G011082F00AtanShifted.hi = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanShifted_exact : atanS q11EdgeS000G011082F00AtanReduced = q11EdgeS000G011082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082F00AtanReduced q11EdgeS000G011082F00AtanRatio q11EdgeS000G011082F00AtanIndex q11EdgeS000G011082F00AtanSeries q11EdgeS000G011082F00AtanShifted
    q11EdgeS000G011082F00AtanIndex_exact q11EdgeS000G011082F00AtanRatio_exact q11EdgeS000G011082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F00AtanSeries.lo = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_737b5412f39e0be4
  have hBridge5 : q11EdgeS000G011082F00AtanSeries.hi = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a466b7b9f829f04
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082F00AtanSeries.lo) = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082F00AtanSeries.hi) = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082F00AtanShifted.lo = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59bb9b1fb65a7e2e
  have hBridge17 : q11EdgeS000G011082F00AtanShifted.hi = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1a066d91ff3495b
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082F00AtanSeries.lo) = q11EdgeS000G011082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082F00AtanSeries.hi) = q11EdgeS000G011082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f722746ecd9e1aaa : q11EdgeS000G011082F00AtanPositive.lo = N3.frac (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_89abc02de2e47b0b : q11EdgeS000G011082F00AtanPositive.hi = N3.frac (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082F00AtanPositive_exact : atanP q11EdgeS000G011082F00AtanMagnitude = q11EdgeS000G011082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082F00AtanMagnitude q11EdgeS000G011082F00AtanReduced q11EdgeS000G011082F00AtanShifted q11EdgeS000G011082F00AtanPositive
    q11EdgeS000G011082F00AtanReduced_exact q11EdgeS000G011082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F00AtanMagnitude = N3.frac (1211011339831252205423) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (1 : Int) * 8416339675000000000 < (1211011339831252205423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1202595000156252205422 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082F00AtanShifted.lo = N3.frac (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_59bb9b1fb65a7e2e
  have hBridge24 : q11EdgeS000G011082F00AtanShifted.hi = N3.frac (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d1a066d91ff3495b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (26233270748147346417074473364943134140657618033433418475446787175766735604460242058516574164098970213336369493368647761166883687247648041680238174251715657 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F00AtanShifted.hi) = N3.frac (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (26233270744714261371933265548498904236509910732937401356325373034993148482446946335638014943757934048295084035890113454590113614912315013050096560198448055 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F00AtanShifted.lo) = N3.frac (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082F00AtanPositive.lo = N3.frac (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f722746ecd9e1aaa
  have hBridge46 : q11EdgeS000G011082F00AtanPositive.hi = N3.frac (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89abc02de2e47b0b
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082F00AtanShifted.hi) = q11EdgeS000G011082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082F00AtanShifted.lo) = q11EdgeS000G011082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082F00AtanValue_exact : atanI q11EdgeS000G011082F00AtanArgument = q11EdgeS000G011082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082F00AtanArgument q11EdgeS000G011082F00AtanMagnitude q11EdgeS000G011082F00AtanPositive q11EdgeS000G011082F00AtanValue
    q11EdgeS000G011082F00AtanMagnitude_exact q11EdgeS000G011082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F00AtanArgument = N3.frac (1211011339831252205423) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (0 : Int) * 8416339675000000000 ≤ (1211011339831252205423 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211011339831252205423 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082F00AtanPositive.lo = N3.frac (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f722746ecd9e1aaa
  have hBridge10 : q11EdgeS000G011082F00AtanPositive.hi = N3.frac (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_89abc02de2e47b0b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1719467515112 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 64907113752334075118496639949666707950118197905001428057057981109508781764536841755551805719559039628281659115521695257489651500142836516384524964424785742201263275114496 rfl
  have hInt13 : (562961407827161776319122838532314192851379125817598321947462605328790975176508272267273573727328509499287881656845259133134059474033715093854744668223734859822477288382471 : Int) * 1099511627776 < ((1719467515112 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 295077944677064632241718520923378223230542546636038253198495875521082885371812194681745316616428149724408015412129533743023510904909427961367387939050414257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G011082F00AtanPositive.lo) = N3.frac (1719467515112) 1099511627776 := root129_rdn_cert (1719467515112 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1719467515114 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 64907115731372868335597174186482627367525305854118306016797843347649553941180489876430385117313417948702554238469590812313139279784333024846836775864127210190240871350271 rfl
  have hInt17 : (562961407827489180824281719953196178406321729494096421771128800262125978873200212361400515753304619244943422964772156130558286852899019447917039256613634282072381872431097 : Int) * 1099511627776 ≤ (1719467515114 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 295077942698025839024617986686562303813135438686921375238756013282942113195168546560866737218673771403987120289181638188200023125267931452905076127611072789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G011082F00AtanPositive.hi) = N3.frac (1719467515114) 1099511627776 := root129_rup_cert (1719467515114 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082F00AtanValue.lo = N3.frac (214933439389) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G011082F00AtanValue.hi = N3.frac (859733757557) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1719467515112 : Int) * 137438953472 = (214933439389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082F00AtanPositive.lo) = q11EdgeS000G011082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1719467515114 : Int) * 549755813888 = (859733757557 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082F00AtanPositive.hi) = q11EdgeS000G011082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082F00 : EV := ⟨⟨((124204321135 : Rat) / 549755813888), ((124204321137 : Rat) / 549755813888)⟩, ⟨((36657405519 : Rat) / 34359738368), ((1173036976609 : Rat) / 1099511627776)⟩, ⟨((214933439389 : Rat) / 137438953472), ((859733757557 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G011082F00AtU_exact : edge q11EdgeS000G011082F00U q11EdgeS000G011082Y = q11EdgeS000G011082F00 := by
  refine q11Edge082_exact q11EdgeS000G011082F00U q11EdgeS000G011082Y q11EdgeS000G011082F00LogArgument q11EdgeS000G011082F00AtanArgument q11EdgeS000G011082F00LogValue q11EdgeS000G011082F00AtanValue q11EdgeS000G011082F00
    q11EdgeS000G011082F00LogArgument_exact q11EdgeS000G011082F00AtanArgument_exact q11EdgeS000G011082F00LogValue_exact q11EdgeS000G011082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082F00U = N3.frac (3633034019493756616269) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (3633034019493756616269 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633034019493756616269 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082F00LogValue.lo = N3.frac (36657405519) (17179869184) := rfl
  have hBridge25 : q11EdgeS000G011082F00LogValue.hi = N3.frac (1173036976609) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (36657405519 : Int) * (34359738368 : Int) = (36657405519 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.lo) = N3.frac (36657405519) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1173036976609 : Int) * (1099511627776 : Int) = (1173036976609 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.hi) = N3.frac (1173036976609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082F00AtanValue.lo = N3.frac (214933439389) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G011082F00AtanValue.hi = N3.frac (859733757557) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((36657405519 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (2297667151 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.lo) - (1 : Rat)) = N3.frac (2297667151) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42953014586371895781794775040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633034019493756616269 : Int) * (2297667151 : Int) * (42953014586371895781794775040000 : Int) = (8347502925056298226790193479619 : Int) * 1250097254127377405000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.lo) - (1 : Rat))) = N3.frac (8347502925056298226790193479619) (42953014586371895781794775040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536912682329648697272434688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (214933439389 : Int) * (536912682329648697272434688 : Int) = (16958932813254829299140625 : Int) * 250019450825475481 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.lo) = N3.frac (16958932813254829299140625) (536912682329648697272434688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42953014586371895781794775040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536912682329648697272434688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42953014586371895781794775040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8347502925056298226790193479619 : Int) * 536912682329648697272434688 + (16958932813254829299140625 : Int) * 42953014586371895781794775040000) * (42953014586371895781794775040000 : Int) = (9704217550116684570721443479619 : Int) * 42953014586371895781794775040000 * 536912682329648697272434688 := rfl
  have hBridge57 : ((q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.lo)) = N3.frac (9704217550116684570721443479619) (42953014586371895781794775040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1173036976609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (73525348833 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.hi) - (1 : Rat)) = N3.frac (73525348833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633034019493756616269 : Int) * (73525348833 : Int) * (1374496466763900665017432801280000 : Int) = (267120093605434577276779947964077 : Int) * 1250097254127377405000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.hi) - (1 : Rat))) = N3.frac (267120093605434577276779947964077) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (859733757557 : Int) * (2147650729318594789089738752 : Int) = (67835731253098220381015625 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.hi) = N3.frac (67835731253098220381015625) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((267120093605434577276779947964077 : Int) * 2147650729318594789089738752 + (67835731253098220381015625 : Int) * 1374496466763900665017432801280000) * (1374496466763900665017432801280000 : Int) = (310534961607417438320629947964077 : Int) * 1374496466763900665017432801280000 * 2147650729318594789089738752 := rfl
  have hBridge77 : ((q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.hi)) = N3.frac (310534961607417438320629947964077) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42953014586371895781794775040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (248408642270 : Int) * 42953014586371895781794775040000 ≤ (9704217550116684570721443479619 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17074434648697859477783229497344 rfl
  have hInt80 : (9704217550116684570721443479619 : Int) * 1099511627776 < ((248408642270 : Int)+1) * 42953014586371895781794775040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25878579937674036304011545542655 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.lo))) = N3.frac (248408642270) 1099511627776 := root129_rdn_cert (248408642270 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1374496466763900665017432801280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((248408642274 : Int)-1) * 1374496466763900665017432801280000 < (310534961607417438320629947964077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 472978837021643845736662933962751 rfl
  have hInt84 : (310534961607417438320629947964077 : Int) * 1099511627776 ≤ (248408642274 : Int) * 1374496466763900665017432801280000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 901517629742256819280769867317248 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.hi))) = N3.frac (248408642274) 1099511627776 := root129_rup_cert (248408642274 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082F00.g.lo = N3.frac (124204321135) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (248408642270 : Int) * 549755813888 = (124204321135 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.lo))) = q11EdgeS000G011082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082F00.g.hi = N3.frac (124204321137) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (248408642274 : Int) * 549755813888 = (124204321137 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082F00AtanValue.hi))) = q11EdgeS000G011082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082F00.l.lo = N3.frac (36657405519) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (36657405519 : Int) * 34359738368 = (36657405519 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.lo) = q11EdgeS000G011082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082F00.l.hi = N3.frac (1173036976609) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1173036976609 : Int) * 1099511627776 = (1173036976609 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082F00LogValue.hi) = q11EdgeS000G011082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082F00.a.lo = N3.frac (214933439389) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214933439389 : Int) * 137438953472 = (214933439389 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G011082F00AtanValue.lo = q11EdgeS000G011082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082F00.a.hi = N3.frac (859733757557) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (859733757557 : Int) * 549755813888 = (859733757557 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G011082F00AtanValue.hi = q11EdgeS000G011082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082F00_exact : edge (q11EdgeS000G011082X + frequencyEdge 0) q11EdgeS000G011082Y = q11EdgeS000G011082F00 := by
  rw [q11EdgeS000G011082F00U_exact]
  exact q11EdgeS000G011082F00AtU_exact

end Li2Lean.P0.Q11Data
end
