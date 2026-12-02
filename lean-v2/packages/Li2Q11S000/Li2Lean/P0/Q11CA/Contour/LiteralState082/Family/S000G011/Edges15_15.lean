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
def q11EdgeS000G011082E2U : Rat := ((507790884175313103769 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082E2LogArgument : Rat := ((258489095013271059860648167945120162005361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082E2AtanArgument : Rat := ((507790884175313103769 : Rat) / 25249019025000000000)
theorem q11EdgeS000G011082E2U_exact : q11EdgeS000G011082X - 2 = q11EdgeS000G011082E2U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 1 - (2 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (507790884175313103769 : Int) * 1250097254127377405000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082X - (2 : Rat)) = N3.frac (507790884175313103769) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082E2U = N3.frac (507790884175313103769) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (507790884175313103769 : Int) * 1250097254127377405000 = (507790884175313103769 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X - (2 : Rat)) = q11EdgeS000G011082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082E2LogArgument_exact : q11EdgeS000G011082E2U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082E2LogArgument := by
  have hBridge1 : q11EdgeS000G011082E2U = N3.frac (507790884175313103769) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (507790884175313103769 : Int) * (507790884175313103769 : Int) * (1562743144776808804440516743304534025000000 : Int) = (257851582051546247910023167945120162005361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082E2U * q11EdgeS000G011082E2U) = N3.frac (257851582051546247910023167945120162005361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2U ^ 2) = (q11EdgeS000G011082E2U * q11EdgeS000G011082E2U) := pow_two q11EdgeS000G011082E2U
  have hBridge8 : (q11EdgeS000G011082E2U ^ 2) = N3.frac (257851582051546247910023167945120162005361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((257851582051546247910023167945120162005361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (258489095013271059860648167945120162005361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082E2U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (258489095013271059860648167945120162005361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082E2LogArgument = N3.frac (258489095013271059860648167945120162005361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (258489095013271059860648167945120162005361 : Int) * 1562743144776808804440516743304534025000000 = (258489095013271059860648167945120162005361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082E2U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082E2AtanArgument_exact : q11EdgeS000G011082E2U / q11EdgeS000G011082Y = q11EdgeS000G011082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G011082E2U = N3.frac (507790884175313103769) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (507790884175313103769 : Int) * 250019450825475481 * (25249019025000000000 : Int) = (507790884175313103769 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082E2U / q11EdgeS000G011082Y) = N3.frac (507790884175313103769) (25249019025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082E2AtanArgument = N3.frac (507790884175313103769) (25249019025000000000) := rfl
  have hInt10 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (507790884175313103769 : Int) * 25249019025000000000 = (507790884175313103769 : Int) * 25249019025000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082E2U / q11EdgeS000G011082Y) = q11EdgeS000G011082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082E2LogK : Int := -3
def q11EdgeS000G011082E2LogDown : Rat := ((727468916617 : Rat) / 549755813888)
def q11EdgeS000G011082E2LogUp : Rat := ((1454937833235 : Rat) / 1099511627776)
def q11EdgeS000G011082E2LogY : Rat := ((177713102729 : Rat) / 1277224730505)
theorem q11EdgeS000G011082E2LogK_exact : logRed q11EdgeS000G011082E2LogArgument = q11EdgeS000G011082E2LogK := by
  have hBridge1 : q11EdgeS000G011082E2LogArgument = N3.frac (258489095013271059860648167945120162005361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (551488075270142168268382046223031790628241 : Int) * 258489095013271059860648167945120162005361 + (-91220143222928227070487733111400017209144 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082E2LogArgument.num = (258489095013271059860648167945120162005361 : Int) ∧ q11EdgeS000G011082E2LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (551488075270142168268382046223031790628241) (-91220143222928227070487733111400017209144) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 258489095013271059860648167945120162005361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (258489095013271059860648167945120162005361 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 258489095013271059860648167945120162005361 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562743144776808804440516743304534025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562743144776808804440516743304534025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562743144776808804440516743304534025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195342893097101100555064592913066753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258489095013271059860648167945120162005361 : Int) * 8 * (195342893097101100555064592913066753125000 : Int) = (258489095013271059860648167945120162005361 : Int) * 1562743144776808804440516743304534025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G011082E2LogArgument / pow2z (-3 : Int)) = N3.frac (258489095013271059860648167945120162005361) (195342893097101100555064592913066753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (195342893097101100555064592913066753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195342893097101100555064592913066753124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (258489095013271059860648167945120162005361 : Int) * 3 ≤ (4 : Int) * 195342893097101100555064592913066753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5904287348591222638313867816906526483917 rfl
  have hBridge43 : (q11EdgeS000G011082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (195342893097101100555064592913066753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195342893097101100555064592913066753124999 rfl
  have hInt46 : (2 : Int) * 195342893097101100555064592913066753125000 ≤ (258489095013271059860648167945120162005361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384781498845610978471815318009226979766083 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G011082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 258489095013271059860648167945120162005361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G011082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G011082E2LogDown_exact : rdn (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK) = q11EdgeS000G011082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G011082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G011082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G011082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G011082E2LogArgument = N3.frac (258489095013271059860648167945120162005361) (1562743144776808804440516743304534025000000) := rfl
  have hInt11 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (195342893097101100555064592913066753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (258489095013271059860648167945120162005361 : Int) * 8 * (195342893097101100555064592913066753125000 : Int) = (258489095013271059860648167945120162005361 : Int) * 1562743144776808804440516743304534025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK) = N3.frac (258489095013271059860648167945120162005361) (195342893097101100555064592913066753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (195342893097101100555064592913066753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1454937833234 : Int) * 195342893097101100555064592913066753125000 ≤ (258489095013271059860648167945120162005361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29616541471569345921680444740203192257136 rfl
  have hInt19 : (258489095013271059860648167945120162005361 : Int) * 1099511627776 < ((1454937833234 : Int)+1) * 195342893097101100555064592913066753125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 165726351625531754633384148172863560867863 rfl
  have hBridge20 : (rdn (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK)) = N3.frac (1454937833234) 1099511627776 := root129_rdn_cert (1454937833234 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G011082E2LogDown = N3.frac (727468916617) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1454937833234 : Int) * 549755813888 = (727468916617 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK)) = q11EdgeS000G011082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G011082E2LogUp_exact : rup (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK) = q11EdgeS000G011082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G011082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G011082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G011082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G011082E2LogArgument = N3.frac (258489095013271059860648167945120162005361) (1562743144776808804440516743304534025000000) := rfl
  have hInt18 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (195342893097101100555064592913066753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (258489095013271059860648167945120162005361 : Int) * 8 * (195342893097101100555064592913066753125000 : Int) = (258489095013271059860648167945120162005361 : Int) * 1562743144776808804440516743304534025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK) = N3.frac (258489095013271059860648167945120162005361) (195342893097101100555064592913066753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (195342893097101100555064592913066753125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1454937833235 : Int)-1) * 195342893097101100555064592913066753125000 < (258489095013271059860648167945120162005361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29616541471569345921680444740203192257135 rfl
  have hInt26 : (258489095013271059860648167945120162005361 : Int) * 1099511627776 ≤ (1454937833235 : Int) * 195342893097101100555064592913066753125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 165726351625531754633384148172863560867864 rfl
  have hBridge27 : (rup (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK)) = N3.frac (1454937833235) 1099511627776 := root129_rup_cert (1454937833235 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G011082E2LogUp = N3.frac (1454937833235) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1454937833235 : Int) * 1099511627776 = (1454937833235 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G011082E2LogArgument / pow2z q11EdgeS000G011082E2LogK)) = q11EdgeS000G011082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G011082E2LogY_exact : logCoordinate q11EdgeS000G011082E2LogDown = q11EdgeS000G011082E2LogY := by
  have hBridge1 : q11EdgeS000G011082E2LogDown = N3.frac (727468916617) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((727468916617 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (177713102729 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082E2LogDown - (1 : Rat)) = N3.frac (177713102729) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((727468916617 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1277224730505 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082E2LogDown + (1 : Rat)) = N3.frac (1277224730505) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177713102729 : Int) * 549755813888 * (1277224730505 : Int) = (177713102729 : Int) * 549755813888 * (1277224730505 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082E2LogDown - (1 : Rat)) / (q11EdgeS000G011082E2LogDown + (1 : Rat))) = N3.frac (177713102729) (1277224730505) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082E2LogDown = ((q11EdgeS000G011082E2LogDown - (1 : Rat)) / (q11EdgeS000G011082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082E2LogDown = N3.frac (177713102729) (1277224730505) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt23 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (177713102729 : Int) * 1277224730505 = (177713102729 : Int) * 1277224730505 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082E2LogDown = q11EdgeS000G011082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082E2LogH0 : Rat := ((895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732 : Rat) / 889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125)
def q11EdgeS000G011082E2LogH1 : Rat := ((183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727 : Rat) / 545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125)
def q11EdgeS000G011082E2LogH2 : Rat := ((67792203150591306033508163762618401706293939941431734344834720393266344672 : Rat) / 334267874256058909516240421232598513443313907749818694533954067541379328125)
def q11EdgeS000G011082E2LogH3 : Rat := ((29720406499933906083203460624721924472673929980567 : Rat) / 204908512859594121508821586778349064587936511798125)
def q11EdgeS000G011082E2LogH4 : Rat := ((2025396739587042402036916 : Rat) / 17944333134349268653105275)
def q11EdgeS000G011082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082E2LogP1 : Rat := ((31581946881568107247441 : Rat) / 1631303012213569877555025)
def q11EdgeS000G011082E2LogP2 : Rat := ((997419368830189493984108316207636989601048481 : Rat) / 2661149517657066513101579049069468371271902750625)
def q11EdgeS000G011082E2LogP3 : Rat := ((31500445525042232880340836406189691176228580406832924954268504187121 : Rat) / 4341141224104661162548576899124656018744336464283359669272130747290640625)
def q11EdgeS000G011082E2LogP4 : Rat := ((994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361 : Rat) / 7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625)
def q11EdgeS000G011082E2LogP5 : Rat := ((31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201 : Rat) / 11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625)
def q11EdgeS000G011082E2LogP6 : Rat := ((992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641 : Rat) / 18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625)
theorem q11EdgeS000G011082E2LogH6_exact : hsum (q11EdgeS000G011082E2LogY ^ 2) 6 0 = q11EdgeS000G011082E2LogH6 := by
  have hBridge1 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt2 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge6 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge8 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082E2LogH5_exact : hsum (q11EdgeS000G011082E2LogY ^ 2) 5 1 = q11EdgeS000G011082E2LogH5 := by
  have hBridge1 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt2 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge6 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge8 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31581946881568107247441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1631303012213569877555025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH6)) = q11EdgeS000G011082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 5 0 q11EdgeS000G011082E2LogH6 q11EdgeS000G011082E2LogH5 q11EdgeS000G011082E2LogH6_exact hBridge32
theorem q11EdgeS000G011082E2LogH4_exact : hsum (q11EdgeS000G011082E2LogY ^ 2) 4 2 = q11EdgeS000G011082E2LogH4 := by
  have hBridge1 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt2 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge6 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge8 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E2LogH4 = N3.frac (2025396739587042402036916) (17944333134349268653105275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17944333134349268653105275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31581946881568107247441 : Int) * (1 : Int) * (17944333134349268653105275 : Int) = (31581946881568107247441 : Int) * 1631303012213569877555025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH5) = N3.frac (31581946881568107247441) (17944333134349268653105275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17944333134349268653105275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17944333134349268653105275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17944333134349268653105275 + (31581946881568107247441 : Int) * 9) * (17944333134349268653105275 : Int) = (2025396739587042402036916 : Int) * 9 * 17944333134349268653105275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH5)) = N3.frac (2025396739587042402036916) (17944333134349268653105275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17944333134349268653105275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17944333134349268653105275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2025396739587042402036916 : Int) * 17944333134349268653105275 = (2025396739587042402036916 : Int) * 17944333134349268653105275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH5)) = q11EdgeS000G011082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 4 1 q11EdgeS000G011082E2LogH5 q11EdgeS000G011082E2LogH4 q11EdgeS000G011082E2LogH5_exact hBridge32
theorem q11EdgeS000G011082E2LogH3_exact : hsum (q11EdgeS000G011082E2LogY ^ 2) 3 3 = q11EdgeS000G011082E2LogH3 := by
  have hBridge1 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt2 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge6 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge8 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E2LogH3 = N3.frac (29720406499933906083203460624721924472673929980567) (204908512859594121508821586778349064587936511798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E2LogH4 = N3.frac (2025396739587042402036916) (17944333134349268653105275) := rfl
  have hInt19 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17944333134349268653105275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29272644694227731644117369539764152083990930256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31581946881568107247441 : Int) * (2025396739587042402036916 : Int) * (29272644694227731644117369539764152083990930256875 : Int) = (63965972243739205583727297851110341240428531956 : Int) * 1631303012213569877555025 * 17944333134349268653105275 := rfl
  have hBridge23 : ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH4) = N3.frac (63965972243739205583727297851110341240428531956) (29272644694227731644117369539764152083990930256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29272644694227731644117369539764152083990930256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204908512859594121508821586778349064587936511798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29272644694227731644117369539764152083990930256875 + (63965972243739205583727297851110341240428531956 : Int) * 7) * (204908512859594121508821586778349064587936511798125 : Int) = (29720406499933906083203460624721924472673929980567 : Int) * 7 * 29272644694227731644117369539764152083990930256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH4)) = N3.frac (29720406499933906083203460624721924472673929980567) (204908512859594121508821586778349064587936511798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204908512859594121508821586778349064587936511798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204908512859594121508821586778349064587936511798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29720406499933906083203460624721924472673929980567 : Int) * 204908512859594121508821586778349064587936511798125 = (29720406499933906083203460624721924472673929980567 : Int) * 204908512859594121508821586778349064587936511798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH4)) = q11EdgeS000G011082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 3 2 q11EdgeS000G011082E2LogH4 q11EdgeS000G011082E2LogH3 q11EdgeS000G011082E2LogH4_exact hBridge32
theorem q11EdgeS000G011082E2LogH2_exact : hsum (q11EdgeS000G011082E2LogY ^ 2) 2 4 = q11EdgeS000G011082E2LogH2 := by
  have hBridge1 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt2 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge6 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge8 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E2LogH2 = N3.frac (67792203150591306033508163762618401706293939941431734344834720393266344672) (334267874256058909516240421232598513443313907749818694533954067541379328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E2LogH3 = N3.frac (29720406499933906083203460624721924472673929980567) (204908512859594121508821586778349064587936511798125) := rfl
  have hInt19 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (204908512859594121508821586778349064587936511798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31581946881568107247441 : Int) * (29720406499933906083203460624721924472673929980567 : Int) * (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) = (938628299379524130260079516098699017631158391467995438043906884990479047 : Int) * 1631303012213569877555025 * 204908512859594121508821586778349064587936511798125 := rfl
  have hBridge23 : ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH3) = N3.frac (938628299379524130260079516098699017631158391467995438043906884990479047) (334267874256058909516240421232598513443313907749818694533954067541379328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 334267874256058909516240421232598513443313907749818694533954067541379328125 + (938628299379524130260079516098699017631158391467995438043906884990479047 : Int) * 5) * (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) = (67792203150591306033508163762618401706293939941431734344834720393266344672 : Int) * 5 * 334267874256058909516240421232598513443313907749818694533954067541379328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH3)) = N3.frac (67792203150591306033508163762618401706293939941431734344834720393266344672) (334267874256058909516240421232598513443313907749818694533954067541379328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67792203150591306033508163762618401706293939941431734344834720393266344672 : Int) * 334267874256058909516240421232598513443313907749818694533954067541379328125 = (67792203150591306033508163762618401706293939941431734344834720393266344672 : Int) * 334267874256058909516240421232598513443313907749818694533954067541379328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH3)) = q11EdgeS000G011082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 2 3 q11EdgeS000G011082E2LogH3 q11EdgeS000G011082E2LogH2 q11EdgeS000G011082E2LogH3_exact hBridge32
theorem q11EdgeS000G011082E2LogH1_exact : hsum (q11EdgeS000G011082E2LogY ^ 2) 1 5 = q11EdgeS000G011082E2LogH1 := by
  have hBridge1 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt2 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge6 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge8 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E2LogH1 = N3.frac (183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727) (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E2LogH2 = N3.frac (67792203150591306033508163762618401706293939941431734344834720393266344672) (334267874256058909516240421232598513443313907749818694533954067541379328125) := rfl
  have hInt19 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334267874256058909516240421232598513443313907749818694533954067541379328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31581946881568107247441 : Int) * (67792203150591306033508163762618401706293939941431734344834720393266344672 : Int) * (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) = (2141009758886448712820513148913105034789278376526718753111659227535875924034846780134793495984352 : Int) * 1631303012213569877555025 * 334267874256058909516240421232598513443313907749818694533954067541379328125 := rfl
  have hBridge23 : ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH2) = N3.frac (2141009758886448712820513148913105034789278376526718753111659227535875924034846780134793495984352) (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 + (2141009758886448712820513148913105034789278376526718753111659227535875924034846780134793495984352 : Int) * 3) * (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) = (183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727 : Int) * 3 * 545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH2)) = N3.frac (183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727) (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727 : Int) * 545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 = (183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727 : Int) * 545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH2)) = q11EdgeS000G011082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 1 4 q11EdgeS000G011082E2LogH2 q11EdgeS000G011082E2LogH1 q11EdgeS000G011082E2LogH2_exact hBridge32
theorem q11EdgeS000G011082E2LogH0_exact : hsum (q11EdgeS000G011082E2LogY ^ 2) 0 6 = q11EdgeS000G011082E2LogH0 := by
  have hBridge1 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt2 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge6 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge8 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E2LogH0 = N3.frac (895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732) (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E2LogH1 = N3.frac (183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727) (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125) := rfl
  have hInt19 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31581946881568107247441 : Int) * (183905073145598351152394998746244238396831298934814640926958537115090474613041094898519110901843727 : Int) * (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) = (5808080251335184509951305633032082408353530141989877103230587301000815551990532975511203712090391150398646541877902652607 : Int) * 1631303012213569877555025 * 545292190160135707318723456791993400086126061674863766521540633662663796067018744355152952217578125 := rfl
  have hBridge23 : ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH1) = N3.frac (5808080251335184509951305633032082408353530141989877103230587301000815551990532975511203712090391150398646541877902652607) (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 + (5808080251335184509951305633032082408353530141989877103230587301000815551990532975511203712090391150398646541877902652607 : Int) * 1) * (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) = (895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732 : Int) * 1 * 889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH1)) = N3.frac (895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732) (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732 : Int) * 889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 = (895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732 : Int) * 889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082E2LogY ^ 2) * q11EdgeS000G011082E2LogH1)) = q11EdgeS000G011082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 0 5 q11EdgeS000G011082E2LogH1 q11EdgeS000G011082E2LogH0 q11EdgeS000G011082E2LogH1_exact hBridge32
theorem q11EdgeS000G011082E2LogP0_exact : (q11EdgeS000G011082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082E2LogP0 := by
  have hBridge1 : q11EdgeS000G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082E2LogP1_exact : (q11EdgeS000G011082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082E2LogP1 := by
  have hBridge1 : q11EdgeS000G011082E2LogP1 = N3.frac (31581946881568107247441) (1631303012213569877555025) := rfl
  have hBridge2 : q11EdgeS000G011082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt4 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge8 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge10 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31581946881568107247441 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1 * 1631303012213569877555025 := rfl
  have hBridge15 : (q11EdgeS000G011082E2LogP0 * (q11EdgeS000G011082E2LogY ^ 2)) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31581946881568107247441 : Int) * 1631303012213569877555025 = (31581946881568107247441 : Int) * 1631303012213569877555025 := rfl
  have hBridge19 : (q11EdgeS000G011082E2LogP0 * (q11EdgeS000G011082E2LogY ^ 2)) = q11EdgeS000G011082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 0 q11EdgeS000G011082E2LogP0 q11EdgeS000G011082E2LogP1 q11EdgeS000G011082E2LogP0_exact hBridge19
theorem q11EdgeS000G011082E2LogP2_exact : (q11EdgeS000G011082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082E2LogP2 := by
  have hBridge1 : q11EdgeS000G011082E2LogP2 = N3.frac (997419368830189493984108316207636989601048481) (2661149517657066513101579049069468371271902750625) := rfl
  have hBridge2 : q11EdgeS000G011082E2LogP1 = N3.frac (31581946881568107247441) (1631303012213569877555025) := rfl
  have hBridge3 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt4 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge8 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge10 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge9.trans hBridge8
  have hInt11 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2661149517657066513101579049069468371271902750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31581946881568107247441 : Int) * (31581946881568107247441 : Int) * (2661149517657066513101579049069468371271902750625 : Int) = (997419368830189493984108316207636989601048481 : Int) * 1631303012213569877555025 * 1631303012213569877555025 := rfl
  have hBridge15 : (q11EdgeS000G011082E2LogP1 * (q11EdgeS000G011082E2LogY ^ 2)) = N3.frac (997419368830189493984108316207636989601048481) (2661149517657066513101579049069468371271902750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2661149517657066513101579049069468371271902750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2661149517657066513101579049069468371271902750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (997419368830189493984108316207636989601048481 : Int) * 2661149517657066513101579049069468371271902750625 = (997419368830189493984108316207636989601048481 : Int) * 2661149517657066513101579049069468371271902750625 := rfl
  have hBridge19 : (q11EdgeS000G011082E2LogP1 * (q11EdgeS000G011082E2LogY ^ 2)) = q11EdgeS000G011082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 1 q11EdgeS000G011082E2LogP1 q11EdgeS000G011082E2LogP2 q11EdgeS000G011082E2LogP1_exact hBridge19
theorem q11EdgeS000G011082E2LogP3_exact : (q11EdgeS000G011082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082E2LogP3 := by
  have hBridge1 : q11EdgeS000G011082E2LogP3 = N3.frac (31500445525042232880340836406189691176228580406832924954268504187121) (4341141224104661162548576899124656018744336464283359669272130747290640625) := rfl
  have hBridge2 : q11EdgeS000G011082E2LogP2 = N3.frac (997419368830189493984108316207636989601048481) (2661149517657066513101579049069468371271902750625) := rfl
  have hBridge3 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt4 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge8 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge10 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge9.trans hBridge8
  have hInt11 : (2661149517657066513101579049069468371271902750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4341141224104661162548576899124656018744336464283359669272130747290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (997419368830189493984108316207636989601048481 : Int) * (31581946881568107247441 : Int) * (4341141224104661162548576899124656018744336464283359669272130747290640625 : Int) = (31500445525042232880340836406189691176228580406832924954268504187121 : Int) * 2661149517657066513101579049069468371271902750625 * 1631303012213569877555025 := rfl
  have hBridge15 : (q11EdgeS000G011082E2LogP2 * (q11EdgeS000G011082E2LogY ^ 2)) = N3.frac (31500445525042232880340836406189691176228580406832924954268504187121) (4341141224104661162548576899124656018744336464283359669272130747290640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4341141224104661162548576899124656018744336464283359669272130747290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4341141224104661162548576899124656018744336464283359669272130747290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31500445525042232880340836406189691176228580406832924954268504187121 : Int) * 4341141224104661162548576899124656018744336464283359669272130747290640625 = (31500445525042232880340836406189691176228580406832924954268504187121 : Int) * 4341141224104661162548576899124656018744336464283359669272130747290640625 := rfl
  have hBridge19 : (q11EdgeS000G011082E2LogP2 * (q11EdgeS000G011082E2LogY ^ 2)) = q11EdgeS000G011082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 2 q11EdgeS000G011082E2LogP2 q11EdgeS000G011082E2LogP3 q11EdgeS000G011082E2LogP2_exact hBridge19
theorem q11EdgeS000G011082E2LogP4_exact : (q11EdgeS000G011082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082E2LogP4 := by
  have hBridge1 : q11EdgeS000G011082E2LogP4 = N3.frac (994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361) (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625) := rfl
  have hBridge2 : q11EdgeS000G011082E2LogP3 = N3.frac (31500445525042232880340836406189691176228580406832924954268504187121) (4341141224104661162548576899124656018744336464283359669272130747290640625) := rfl
  have hBridge3 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt4 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge8 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge10 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge9.trans hBridge8
  have hInt11 : (4341141224104661162548576899124656018744336464283359669272130747290640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31500445525042232880340836406189691176228580406832924954268504187121 : Int) * (31581946881568107247441 : Int) * (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 : Int) = (994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361 : Int) * 4341141224104661162548576899124656018744336464283359669272130747290640625 * 1631303012213569877555025 := rfl
  have hBridge15 : (q11EdgeS000G011082E2LogP3 * (q11EdgeS000G011082E2LogY ^ 2)) = N3.frac (994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361) (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361 : Int) * 7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 = (994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361 : Int) * 7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 := rfl
  have hBridge19 : (q11EdgeS000G011082E2LogP3 * (q11EdgeS000G011082E2LogY ^ 2)) = q11EdgeS000G011082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 3 q11EdgeS000G011082E2LogP3 q11EdgeS000G011082E2LogP4 q11EdgeS000G011082E2LogP3_exact hBridge19
theorem q11EdgeS000G011082E2LogP5_exact : (q11EdgeS000G011082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082E2LogP5 := by
  have hBridge1 : q11EdgeS000G011082E2LogP5 = N3.frac (31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201) (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625) := rfl
  have hBridge2 : q11EdgeS000G011082E2LogP4 = N3.frac (994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361) (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625) := rfl
  have hBridge3 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt4 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge8 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge10 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge9.trans hBridge8
  have hInt11 : (7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (994845397317613585508952833512320704030073544391671869813928050393121907036986694512407361 : Int) * (31581946881568107247441 : Int) * (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 : Int) = (31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201 : Int) * 7081716755326437757386018919376537663456182619154074889890138099515114234636607069547440937890625 * 1631303012213569877555025 := rfl
  have hBridge15 : (q11EdgeS000G011082E2LogP4 * (q11EdgeS000G011082E2LogY ^ 2)) = N3.frac (31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201) (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201 : Int) * 11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 = (31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201 : Int) * 11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 := rfl
  have hBridge19 : (q11EdgeS000G011082E2LogP4 * (q11EdgeS000G011082E2LogY ^ 2)) = q11EdgeS000G011082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 4 q11EdgeS000G011082E2LogP4 q11EdgeS000G011082E2LogP5 q11EdgeS000G011082E2LogP4_exact hBridge19
theorem q11EdgeS000G011082E2LogP6_exact : (q11EdgeS000G011082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082E2LogP6 := by
  have hBridge1 : q11EdgeS000G011082E2LogP6 = N3.frac (992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641) (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625) := rfl
  have hBridge2 : q11EdgeS000G011082E2LogP5 = N3.frac (31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201) (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625) := rfl
  have hBridge3 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hInt4 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge8 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge10 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge9.trans hBridge8
  have hInt11 : (11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31419154493457391023527157196810907013023287360827736768234570470235527597352389912960162669733775926480216813201 : Int) * (31581946881568107247441 : Int) * (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 : Int) = (992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641 : Int) * 11552425874607326337168774158686075070951608252845258393473392007313577343674502443428899468492841734608133827255869140625 * 1631303012213569877555025 := rfl
  have hBridge15 : (q11EdgeS000G011082E2LogP5 * (q11EdgeS000G011082E2LogY ^ 2)) = N3.frac (992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641) (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641 : Int) * 18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 = (992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641 : Int) * 18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 := rfl
  have hBridge19 : (q11EdgeS000G011082E2LogP5 * (q11EdgeS000G011082E2LogY ^ 2)) = q11EdgeS000G011082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2LogY ^ 2) 5 q11EdgeS000G011082E2LogP5 q11EdgeS000G011082E2LogP6 q11EdgeS000G011082E2LogP5_exact hBridge19
def q11EdgeS000G011082E2LogPositive : QI := ⟨((-1978400172367 : Rat) / 1099511627776), ((-1978400172333 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082E2LogPositive_exact : logPos q11EdgeS000G011082E2LogArgument q11EdgeS000G011082E2LogK = q11EdgeS000G011082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082E2LogArgument q11EdgeS000G011082E2LogK q11EdgeS000G011082E2LogDown q11EdgeS000G011082E2LogUp q11EdgeS000G011082E2LogY q11EdgeS000G011082E2LogH0 q11EdgeS000G011082E2LogP6 q11EdgeS000G011082E2LogPositive
    q11EdgeS000G011082E2LogDown_exact q11EdgeS000G011082E2LogUp_exact q11EdgeS000G011082E2LogY_exact q11EdgeS000G011082E2LogH0_exact q11EdgeS000G011082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E2LogDown = N3.frac (727468916617) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082E2LogUp = N3.frac (1454937833235) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082E2LogY = N3.frac (177713102729) (1277224730505) := rfl
  have hBridge7 : q11EdgeS000G011082E2LogH0 = N3.frac (895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732) (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125) := rfl
  have hBridge8 : q11EdgeS000G011082E2LogP6 = N3.frac (992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641) (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (727468916617 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727468916616 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1277224730505 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277224730504 rfl
  have hInt15 : (0 : Int) * 1277224730505 ≤ (177713102729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177713102729 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G011082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (177713102729 : Int) * (895344872596099312471946915851859862871627365611074773400681771864146271014927221119536462786039204715224951240579826480732 : Int) * (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 : Int) = (159114515321554014042013373187416290356217366964248573065455756401930768092758036339274681799956670734578232950161178696895320455117628 : Int) * 1277224730505 * 889536792344764127961995610218827780463273835469084896297451184563145455462936688144025259073948813564826304698701923828125 := rfl
  have hBridge21 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0) = N3.frac (159114515321554014042013373187416290356217366964248573065455756401930768092758036339274681799956670734578232950161178696895320455117628) (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (159114515321554014042013373187416290356217366964248573065455756401930768092758036339274681799956670734578232950161178696895320455117628 : Int) * (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 : Int) = (318229030643108028084026746374832580712434733928497146130911512803861536185516072678549363599913341469156465900322357393790640910235256 : Int) * 1 * 1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) = N3.frac (318229030643108028084026746374832580712434733928497146130911512803861536185516072678549363599913341469156465900322357393790640910235256) (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (24069947762305681016798343061984909405746643207885186123011284989126765596905351826115052552554449803596220529364065737380060210832334903365059422974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (177713102729 : Int) * (992278068276153234718082504908412162832923794532195525728027823641597074933457181071806329297406029308244826093737227133369508982268641 : Int) * (24069947762305681016798343061984909405746643207885186123011284989126765596905351826115052552554449803596220529364065737380060210832334903365059422974853515625 : Int) = (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289 : Int) * 1277224730505 * 18845507127620915950593738117594287151299934661051167650958688629050134222843488196144691790849822058501059864242552292216868759864065722900390625 := rfl
  have hBridge31 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) = N3.frac (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289) (24069947762305681016798343061984909405746643207885186123011284989126765596905351826115052552554449803596220529364065737380060210832334903365059422974853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1277224730505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (177713102729 : Int) * (177713102729 : Int) * (1631303012213569877555025 : Int) = (31581946881568107247441 : Int) * 1277224730505 * 1277224730505 := rfl
  have hBridge36 : (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) = N3.frac (31581946881568107247441) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G011082E2LogY ^ 2) = (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogY) := pow_two q11EdgeS000G011082E2LogY
  have hBridge38 : (q11EdgeS000G011082E2LogY ^ 2) = N3.frac (31581946881568107247441) (1631303012213569877555025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1631303012213569877555025 - (31581946881568107247441 : Int) * 1) * (1631303012213569877555025 : Int) = (1599721065332001770307584 : Int) * 1 * 1631303012213569877555025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2)) = N3.frac (1599721065332001770307584) (1631303012213569877555025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (24069947762305681016798343061984909405746643207885186123011284989126765596905351826115052552554449803596220529364065737380060210832334903365059422974853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1631303012213569877555025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23603954745692691968858784255215484003676255164455386330903558664285307648538912307890196840428952168862848867468499128574065044279097604451388620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1599721065332001770307584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289 : Int) * 1631303012213569877555025 * (23603954745692691968858784255215484003676255164455386330903558664285307648538912307890196840428952168862848867468499128574065044279097604451388620800000000000 : Int) = (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289 : Int) * 24069947762305681016798343061984909405746643207885186123011284989126765596905351826115052552554449803596220529364065737380060210832334903365059422974853515625 * (1599721065332001770307584 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))) = N3.frac (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289) (23603954745692691968858784255215484003676255164455386330903558664285307648538912307890196840428952168862848867468499128574065044279097604451388620800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23603954745692691968858784255215484003676255164455386330903558664285307648538912307890196840428952168862848867468499128574065044279097604451388620800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289 : Int) * (11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 : Int) = (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289 : Int) * 1 * 23603954745692691968858784255215484003676255164455386330903558664285307648538912307890196840428952168862848867468499128574065044279097604451388620800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2)))) = N3.frac (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289) (11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G011082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G011082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G011082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G011082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1454937833235 : Int) * 549755813888 - (727468916617 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G011082E2LogUp - q11EdgeS000G011082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1454937833234 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (727468916617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1454937833234 : Int) = (1 : Int) * 1099511627776 * (727468916617 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G011082E2LogUp - q11EdgeS000G011082E2LogDown) / q11EdgeS000G011082E2LogDown) = N3.frac (1) (1454937833234) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (302917419236389546933687731275265378047178607943844124579929002858328114822916041284590859452171552833739893799179072150033834734915085923792820633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((318229030643108028084026746374832580712434733928497146130911512803861536185516072678549363599913341469156465900322357393790640910235256 : Int) * 11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 - (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289 : Int) * 1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125) * (302917419236389546933687731275265378047178607943844124579929002858328114822916041284590859452171552833739893799179072150033834734915085923792820633600000000000 : Int) = (84846280648801087622296701473556459272246607417675085749263704806223216763976969306834552042610360400058656276219870448886516882978498871687466422593442483833 : Int) * 1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 * 11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) = N3.frac (84846280648801087622296701473556459272246607417675085749263704806223216763976969306834552042610360400058656276219870448886516882978498871687466422593442483833) (302917419236389546933687731275265378047178607943844124579929002858328114822916041284590859452171552833739893799179072150033834734915085923792820633600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G011082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (302917419236389546933687731275265378047178607943844124579929002858328114822916041284590859452171552833739893799179072150033834734915085923792820633600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2958177922230366669274294250735013457491978593201602779100869168538360496317539465669832611837612820641991150382608126465174167333155135974539264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((84846280648801087622296701473556459272246607417675085749263704806223216763976969306834552042610360400058656276219870448886516882978498871687466422593442483833 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 302917419236389546933687731275265378047178607943844124579929002858328114822916041284590859452171552833739893799179072150033834734915085923792820633600000000000) * (2958177922230366669274294250735013457491978593201602779100869168538360496317539465669832611837612820641991150382608126465174167333155135974539264000000000000000000000 : Int) = (-5322781099705019336139254909741029021611497981076160985041549290107148969556841981355055742665473464288740652495112975674670964830286577151854595149865226695228324431 : Int) * 302917419236389546933687731275265378047178607943844124579929002858328114822916041284590859452171552833739893799179072150033834734915085923792820633600000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) + ((q11EdgeS000G011082E2LogK : Rat) * L2.hi)) = N3.frac (-5322781099705019336139254909741029021611497981076160985041549290107148969556841981355055742665473464288740652495112975674670964830286577151854595149865226695228324431) (2958177922230366669274294250735013457491978593201602779100869168538360496317539465669832611837612820641991150382608126465174167333155135974539264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((318229030643108028084026746374832580712434733928497146130911512803861536185516072678549363599913341469156465900322357393790640910235256 : Int) * 11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 + (176340814283293695742400245548686297429800461961128551961619171137389435855275386858936672524022320079680097586279063629084101733682195237508221289 : Int) * 1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125) * (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 : Int) = (50907768394711949653303466712999803126247502411442905677960982284151800529417776208443213140821465753775081224186069274989305289562889656409891466871318706001 : Int) * 1136138389876823510384051178143735335979212228557019666932477961522056470508764791530629890146637079271499765365934579884701991064453125 * 11801977372846345984429392127607742001838127582227693165451779332142653824269456153945098420214476084431424433734249564287032522139548802225694310400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) = N3.frac (50907768394711949653303466712999803126247502411442905677960982284151800529417776208443213140821465753775081224186069274989305289562889656409891466871318706001) (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1454937833234 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((50907768394711949653303466712999803126247502411442905677960982284151800529417776208443213140821465753775081224186069274989305289562889656409891466871318706001 : Int) * 1454937833234 + (1 : Int) * 181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000) * (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 : Int) = (50907768394836869390346693706803666581226513310778849067592871608713817949833212468884821672302561770682854124022281780515535369385745195669485973111318706001 : Int) * 181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 * 1454937833234 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) + ((q11EdgeS000G011082E2LogUp - q11EdgeS000G011082E2LogDown) / q11EdgeS000G011082E2LogDown)) = N3.frac (50907768394836869390346693706803666581226513310778849067592871608713817949833212468884821672302561770682854124022281780515535369385745195669485973111318706001) (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G011082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (8874533766691100007822882752205040372475935779604808337302607505615081488952618397009497835512838461925973451147824379395522501999465407923617792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((50907768394836869390346693706803666581226513310778849067592871608713817949833212468884821672302561770682854124022281780515535369385745195669485973111318706001 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000) * (8874533766691100007822882752205040372475935779604808337302607505615081488952618397009497835512838461925973451147824379395522501999465407923617792000000000000000000000 : Int) = (-15968343298843758359125092650253590375266174276408694122189121980708223895209056066627223817185014416061538173046653951131222022985138627816546841012188435439003963667 : Int) * 181750451541833728160212638765159226828307164766306474747957401714996868893749624770754515671302931700243936279507443290020300840949051554275692380160000000000 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) + ((q11EdgeS000G011082E2LogUp - q11EdgeS000G011082E2LogDown) / q11EdgeS000G011082E2LogDown)) + ((q11EdgeS000G011082E2LogK : Rat) * L2.lo)) = N3.frac (-15968343298843758359125092650253590375266174276408694122189121980708223895209056066627223817185014416061538173046653951131222022985138627816546841012188435439003963667) (8874533766691100007822882752205040372475935779604808337302607505615081488952618397009497835512838461925973451147824379395522501999465407923617792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2958177922230366669274294250735013457491978593201602779100869168538360496317539465669832611837612820641991150382608126465174167333155135974539264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1978400172367 : Int) * 2958177922230366669274294250735013457491978593201602779100869168538360496317539465669832611837612820641991150382608126465174167333155135974539264000000000000000000000 ≤ (-5322781099705019336139254909741029021611497981076160985041549290107148969556841981355055742665473464288740652495112975674670964830286577151854595149865226695228324431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 818175857848359235268962578880248459137703661768341357159762394239351368811536546239707218077306621034511628638942720836979697180746570515527817310255952890161004544 rfl
  have hInt114 : (-5322781099705019336139254909741029021611497981076160985041549290107148969556841981355055742665473464288740652495112975674670964830286577151854595149865226695228324431 : Int) * 1099511627776 < ((-1978400172367 : Int)+1) * 2958177922230366669274294250735013457491978593201602779100869168538360496317539465669832611837612820641991150382608126465174167333155135974539264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2140002064382007434005331671854764998354274931433261421941106774299009127506002919430125393760306199607479521743665405628194470152408565459011446689744047109838995455 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) + ((q11EdgeS000G011082E2LogK : Rat) * L2.hi))) = N3.frac (-1978400172367) 1099511627776 := root129_rdn_cert (-1978400172367 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (8874533766691100007822882752205040372475935779604808337302607505615081488952618397009497835512838461925973451147824379395522501999465407923617792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1978400172333 : Int)-1) * 8874533766691100007822882752205040372475935779604808337302607505615081488952618397009497835512838461925973451147824379395522501999465407923617792000000000000000000000 < (-15968343298843758359125092650253590375266174276408694122189121980708223895209056066627223817185014416061538173046653951131222022985138627816546841012188435439003963667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7892032281582582023989078712580928711847227207873740287718566082145070170382578584428155586001417668676827306796433635267763284370598932886584422418066748380867985407 rfl
  have hInt118 : (-15968343298843758359125092650253590375266174276408694122189121980708223895209056066627223817185014416061538173046653951131222022985138627816546841012188435439003963667 : Int) * 1099511627776 ≤ (-1978400172333 : Int) * 8874533766691100007822882752205040372475935779604808337302607505615081488952618397009497835512838461925973451147824379395522501999465407923617792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 982501485108517983833804039624111660628708571731068049584041423470011318570039812581342249511420793249146144351390744127759217628866475037033369581933251619132014592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) + ((q11EdgeS000G011082E2LogUp - q11EdgeS000G011082E2LogDown) / q11EdgeS000G011082E2LogDown)) + ((q11EdgeS000G011082E2LogK : Rat) * L2.lo))) = N3.frac (-1978400172333) 1099511627776 := root129_rup_cert (-1978400172333 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G011082E2LogPositive.lo = N3.frac (-1978400172367) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G011082E2LogPositive.hi = N3.frac (-1978400172333) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1978400172367 : Int) * 1099511627776 = (-1978400172367 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) + ((q11EdgeS000G011082E2LogK : Rat) * L2.hi))) = q11EdgeS000G011082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1978400172333 : Int) * 1099511627776 = (-1978400172333 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082E2LogY * q11EdgeS000G011082E2LogP6) / ((1 : Rat) - (q11EdgeS000G011082E2LogY ^ 2))))) + ((q11EdgeS000G011082E2LogUp - q11EdgeS000G011082E2LogDown) / q11EdgeS000G011082E2LogDown)) + ((q11EdgeS000G011082E2LogK : Rat) * L2.lo))) = q11EdgeS000G011082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G011082E2LogValue : QI := ⟨((-1978400172367 : Rat) / 1099511627776), ((-1978400172333 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G011082E2LogValue_exact : logI q11EdgeS000G011082E2LogArgument = q11EdgeS000G011082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082E2LogArgument q11EdgeS000G011082E2LogK q11EdgeS000G011082E2LogPositive q11EdgeS000G011082E2LogValue q11EdgeS000G011082E2LogK_exact q11EdgeS000G011082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E2LogArgument = N3.frac (258489095013271059860648167945120162005361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (258489095013271059860648167945120162005361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 258489095013271059860648167945120162005360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082E2LogPositive.lo = N3.frac (-1978400172367) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082E2LogPositive.hi = N3.frac (-1978400172333) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G011082E2LogValue.lo = N3.frac (-1978400172367) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082E2LogValue.hi = N3.frac (-1978400172333) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1978400172367 : Int) * 1099511627776 = (-1978400172367 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082E2LogPositive.lo = q11EdgeS000G011082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1978400172333 : Int) * 1099511627776 = (-1978400172333 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G011082E2LogPositive.hi = q11EdgeS000G011082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082E2AtanMagnitude : Rat := ((507790884175313103769 : Rat) / 25249019025000000000)
def q11EdgeS000G011082E2AtanReduced : Rat := ((25249019025000000000 : Rat) / 507790884175313103769)
def q11EdgeS000G011082E2AtanRatio : Rat := ((25249019025000000000 : Rat) / 507790884175313103769)
def q11EdgeS000G011082E2AtanDown : Rat := ((54671304415 : Rat) / 1099511627776)
def q11EdgeS000G011082E2AtanUp : Rat := ((1708478263 : Rat) / 34359738368)
def q11EdgeS000G011082E2AtanIndex : Nat := 0
theorem q11EdgeS000G011082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082E2AtanArgument = q11EdgeS000G011082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082E2AtanArgument = N3.frac (507790884175313103769) (25249019025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (0 : Int) * 25249019025000000000 ≤ (507790884175313103769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507790884175313103769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082E2AtanMagnitude = N3.frac (507790884175313103769) (25249019025000000000) := rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507790884175313103769 : Int) * 25249019025000000000 = (507790884175313103769 : Int) * 25249019025000000000 := rfl
  have hBridge11 : q11EdgeS000G011082E2AtanArgument = q11EdgeS000G011082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082E2AtanMagnitude = q11EdgeS000G011082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G011082E2AtanMagnitude = N3.frac (507790884175313103769) (25249019025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (1 : Int) * 25249019025000000000 < (507790884175313103769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482541865150313103768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25249019025000000000 * (507790884175313103769 : Int) = (25249019025000000000 : Int) * 1 * (507790884175313103769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082E2AtanMagnitude) = N3.frac (25249019025000000000) (507790884175313103769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082E2AtanReduced = N3.frac (25249019025000000000) (507790884175313103769) := rfl
  have hInt14 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25249019025000000000 : Int) * 507790884175313103769 = (25249019025000000000 : Int) * 507790884175313103769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082E2AtanMagnitude) = q11EdgeS000G011082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082E2AtanIndex_exact : atIdx q11EdgeS000G011082E2AtanReduced = q11EdgeS000G011082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G011082E2AtanReduced = N3.frac (25249019025000000000) (507790884175313103769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (507790884175313103769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507790884175313103768 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25249019025000000000 : Int) * 8 < (1 : Int) * 507790884175313103769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305798731975313103768 rfl
  have hBridge13 : q11EdgeS000G011082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082E2AtanIndex]
theorem q11EdgeS000G011082E2AtanRatio_exact : (q11EdgeS000G011082E2AtanReduced - (q11EdgeS000G011082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082E2AtanReduced * ((q11EdgeS000G011082E2AtanIndex : Rat) / 4)) = q11EdgeS000G011082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G011082E2AtanReduced = N3.frac (25249019025000000000) (507790884175313103769) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25249019025000000000 : Int) * 1 - (0 : Int) * 507790884175313103769) * (507790884175313103769 : Int) = (25249019025000000000 : Int) * 507790884175313103769 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082E2AtanReduced - ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (25249019025000000000) (507790884175313103769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25249019025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 507790884175313103769 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082E2AtanReduced * ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082E2AtanReduced * ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25249019025000000000 : Int) * 1 * (507790884175313103769 : Int) = (25249019025000000000 : Int) * 507790884175313103769 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082E2AtanReduced - ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082E2AtanReduced * ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25249019025000000000) (507790884175313103769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082E2AtanRatio = N3.frac (25249019025000000000) (507790884175313103769) := rfl
  have hInt35 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (507790884175313103769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25249019025000000000 : Int) * 507790884175313103769 = (25249019025000000000 : Int) * 507790884175313103769 := rfl
  have hBridge38 : ((q11EdgeS000G011082E2AtanReduced - ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082E2AtanReduced * ((q11EdgeS000G011082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082E2AtanDown_exact : rdn q11EdgeS000G011082E2AtanRatio = q11EdgeS000G011082E2AtanDown := by
  have hBridge1 : q11EdgeS000G011082E2AtanRatio = N3.frac (25249019025000000000) (507790884175313103769) := rfl
  have hInt2 : 0 < (507790884175313103769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (54671304415 : Int) * 507790884175313103769 ≤ (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14393514306517159865 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 < ((54671304415 : Int)+1) * 507790884175313103769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493397369868795943903 rfl
  have hBridge5 : (rdn q11EdgeS000G011082E2AtanRatio) = N3.frac (54671304415) 1099511627776 := root129_rdn_cert (54671304415 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54671304415 : Int) * 1099511627776 = (54671304415 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082E2AtanRatio) = q11EdgeS000G011082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082E2AtanUp_exact : rup q11EdgeS000G011082E2AtanRatio = q11EdgeS000G011082E2AtanUp := by
  have hBridge1 : q11EdgeS000G011082E2AtanRatio = N3.frac (25249019025000000000) (507790884175313103769) := rfl
  have hInt2 : 0 < (507790884175313103769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((54671304416 : Int)-1) * 507790884175313103769 < (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14393514306517159864 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 ≤ (54671304416 : Int) * 507790884175313103769 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 493397369868795943904 rfl
  have hBridge5 : (rup q11EdgeS000G011082E2AtanRatio) = N3.frac (54671304416) 1099511627776 := root129_rup_cert (54671304416 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082E2AtanUp = N3.frac (1708478263) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (54671304416 : Int) * 34359738368 = (1708478263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082E2AtanRatio) = q11EdgeS000G011082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082E2AtanH0 : Rat := ((255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799 : Rat) / (99 * 2 ^ 400))
def q11EdgeS000G011082E2AtanH1 : Rat := ((70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953 : Rat) / (99 * 2 ^ 320))
def q11EdgeS000G011082E2AtanH2 : Rat := ((174609546946214609346367485589251561205347848373082194628295518202145223699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS000G011082E2AtanH3 : Rat := ((144410991535237417956712840300863724000495953060799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G011082E2AtanH4 : Rat := ((13271283452022982535337911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082E2AtanP1 : Rat := ((2988951526437598492225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082E2AtanP2 : Rat := ((8933831227393650038413918211097593385450625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082E2AtanP3 : Rat := ((26702788484054134359927321830048585824000927919203076752183890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082E2AtanP4 : Rat := ((79813340399553931540538984484198594746201129784594356236779336726547464263434312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082E2AtanP5 : Rat := ((238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082E2AtanP6 : Rat := ((713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082E2AtanH6_exact : hsum (-q11EdgeS000G011082E2AtanDown ^ 2) 6 0 = q11EdgeS000G011082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge8 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (-2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082E2AtanH5_exact : hsum (-q11EdgeS000G011082E2AtanDown ^ 2) 5 1 = q11EdgeS000G011082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge8 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (-2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2988951526437598492225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH6)) = q11EdgeS000G011082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E2AtanDown ^ 2) 5 0 q11EdgeS000G011082E2AtanH6 q11EdgeS000G011082E2AtanH5 q11EdgeS000G011082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e97f51e74988880c : q11EdgeS000G011082E2AtanH4 = N3.frac (13271283452022982535337911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanH4_exact : hsum (-q11EdgeS000G011082E2AtanDown ^ 2) 4 2 = q11EdgeS000G011082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge8 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (-2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E2AtanH4 = N3.frac (13271283452022982535337911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e97f51e74988880c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2988951526437598492225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2988951526437598492225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH5) = N3.frac (-2988951526437598492225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2988951526437598492225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13271283452022982535337911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH5)) = N3.frac (13271283452022982535337911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13271283452022982535337911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13271283452022982535337911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH5)) = q11EdgeS000G011082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E2AtanDown ^ 2) 4 1 q11EdgeS000G011082E2AtanH5 q11EdgeS000G011082E2AtanH4 q11EdgeS000G011082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5bef0831643eaf2 : q11EdgeS000G011082E2AtanH3 = N3.frac (144410991535237417956712840300863724000495953060799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanH3_exact : hsum (-q11EdgeS000G011082E2AtanDown ^ 2) 3 3 = q11EdgeS000G011082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge8 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (-2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E2AtanH3 = N3.frac (144410991535237417956712840300863724000495953060799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5bef0831643eaf2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E2AtanH4 = N3.frac (13271283452022982535337911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e97f51e74988880c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2988951526437598492225 : Int) * (13271283452022982535337911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-39667222931710135064565448292613563634481241975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH4) = N3.frac (-39667222931710135064565448292613563634481241975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-39667222931710135064565448292613563634481241975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144410991535237417956712840300863724000495953060799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH4)) = N3.frac (144410991535237417956712840300863724000495953060799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144410991535237417956712840300863724000495953060799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144410991535237417956712840300863724000495953060799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH4)) = q11EdgeS000G011082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E2AtanDown ^ 2) 3 2 q11EdgeS000G011082E2AtanH4 q11EdgeS000G011082E2AtanH3 q11EdgeS000G011082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2596dc243d0e1133 : q11EdgeS000G011082E2AtanH2 = N3.frac (174609546946214609346367485589251561205347848373082194628295518202145223699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanH2_exact : hsum (-q11EdgeS000G011082E2AtanDown ^ 2) 2 4 = q11EdgeS000G011082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge8 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (-2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E2AtanH2 = N3.frac (174609546946214609346367485589251561205347848373082194628295518202145223699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2596dc243d0e1133
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E2AtanH3 = N3.frac (144410991535237417956712840300863724000495953060799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5bef0831643eaf2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2988951526437598492225 : Int) * (144410991535237417956712840300863724000495953060799 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-61662493369087856475793396859474372314611483520816445148699145164826825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH3) = N3.frac (-61662493369087856475793396859474372314611483520816445148699145164826825) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-61662493369087856475793396859474372314611483520816445148699145164826825 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174609546946214609346367485589251561205347848373082194628295518202145223699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH3)) = N3.frac (174609546946214609346367485589251561205347848373082194628295518202145223699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174609546946214609346367485589251561205347848373082194628295518202145223699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174609546946214609346367485589251561205347848373082194628295518202145223699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH3)) = q11EdgeS000G011082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E2AtanDown ^ 2) 2 3 q11EdgeS000G011082E2AtanH3 q11EdgeS000G011082E2AtanH2 q11EdgeS000G011082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_57597dd538ddf625 : q11EdgeS000G011082E2AtanH1 = N3.frac (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanH1_exact : hsum (-q11EdgeS000G011082E2AtanDown ^ 2) 1 5 = q11EdgeS000G011082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge8 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (-2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E2AtanH1 = N3.frac (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57597dd538ddf625
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E2AtanH2 = N3.frac (174609546946214609346367485589251561205347848373082194628295518202145223699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2596dc243d0e1133
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2988951526437598492225 : Int) * (174609546946214609346367485589251561205347848373082194628295518202145223699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-104379894375093134200214564966002853507445549921045633002476315910919771187144241465033547448055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH2) = N3.frac (-104379894375093134200214564966002853507445549921045633002476315910919771187144241465033547448055) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-104379894375093134200214564966002853507445549921045633002476315910919771187144241465033547448055 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH2)) = N3.frac (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH2)) = q11EdgeS000G011082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E2AtanDown ^ 2) 1 4 q11EdgeS000G011082E2AtanH2 q11EdgeS000G011082E2AtanH1 q11EdgeS000G011082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e335821883ab20f8 : q11EdgeS000G011082E2AtanH0 = N3.frac (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanH0_exact : hsum (-q11EdgeS000G011082E2AtanDown ^ 2) 0 6 = q11EdgeS000G011082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge8 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (-2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E2AtanH0 = N3.frac (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e335821883ab20f8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E2AtanH1 = N3.frac (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57597dd538ddf625
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2988951526437598492225 : Int) * (70383192291014939584835501738629216928381803687848495775249896742222331179573993909292715321458953 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-210371950033780118585422260357924934121747336209619512207166178204491502697448500745001352493286143756558872020027140425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH1) = N3.frac (-210371950033780118585422260357924934121747336209619512207166178204491502697448500745001352493286143756558872020027140425) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-210371950033780118585422260357924934121747336209619512207166178204491502697448500745001352493286143756558872020027140425 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH1)) = N3.frac (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082E2AtanDown ^ 2)) * q11EdgeS000G011082E2AtanH1)) = q11EdgeS000G011082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E2AtanDown ^ 2) 0 5 q11EdgeS000G011082E2AtanH1 q11EdgeS000G011082E2AtanH0 q11EdgeS000G011082E2AtanH1_exact hBridge33
theorem q11EdgeS000G011082E2AtanP0_exact : (q11EdgeS000G011082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84f67565f2766c4d : q11EdgeS000G011082E2AtanP1 = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanP1_exact : (q11EdgeS000G011082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G011082E2AtanP1 = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84f67565f2766c4d
  have hBridge2 : q11EdgeS000G011082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge10 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2988951526437598492225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E2AtanP0 * (q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2988951526437598492225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2988951526437598492225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E2AtanP0 * (q11EdgeS000G011082E2AtanDown ^ 2)) = q11EdgeS000G011082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2AtanDown ^ 2) 0 q11EdgeS000G011082E2AtanP0 q11EdgeS000G011082E2AtanP1 q11EdgeS000G011082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ad13c614499d9970 : q11EdgeS000G011082E2AtanP2 = N3.frac (8933831227393650038413918211097593385450625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanP2_exact : (q11EdgeS000G011082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G011082E2AtanP2 = N3.frac (8933831227393650038413918211097593385450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad13c614499d9970
  have hBridge2 : q11EdgeS000G011082E2AtanP1 = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_84f67565f2766c4d
  have hBridge3 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge10 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2988951526437598492225 : Int) * (2988951526437598492225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (8933831227393650038413918211097593385450625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E2AtanP1 * (q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (8933831227393650038413918211097593385450625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8933831227393650038413918211097593385450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (8933831227393650038413918211097593385450625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E2AtanP1 * (q11EdgeS000G011082E2AtanDown ^ 2)) = q11EdgeS000G011082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2AtanDown ^ 2) 1 q11EdgeS000G011082E2AtanP1 q11EdgeS000G011082E2AtanP2 q11EdgeS000G011082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3a004c1e5163906b : q11EdgeS000G011082E2AtanP3 = N3.frac (26702788484054134359927321830048585824000927919203076752183890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanP3_exact : (q11EdgeS000G011082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G011082E2AtanP3 = N3.frac (26702788484054134359927321830048585824000927919203076752183890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a004c1e5163906b
  have hBridge2 : q11EdgeS000G011082E2AtanP2 = N3.frac (8933831227393650038413918211097593385450625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ad13c614499d9970
  have hBridge3 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge10 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8933831227393650038413918211097593385450625 : Int) * (2988951526437598492225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (26702788484054134359927321830048585824000927919203076752183890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E2AtanP2 * (q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (26702788484054134359927321830048585824000927919203076752183890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26702788484054134359927321830048585824000927919203076752183890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (26702788484054134359927321830048585824000927919203076752183890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E2AtanP2 * (q11EdgeS000G011082E2AtanDown ^ 2)) = q11EdgeS000G011082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2AtanDown ^ 2) 2 q11EdgeS000G011082E2AtanP2 q11EdgeS000G011082E2AtanP3 q11EdgeS000G011082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d3480246ae80820 : q11EdgeS000G011082E2AtanP4 = N3.frac (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanP4_exact : (q11EdgeS000G011082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G011082E2AtanP4 = N3.frac (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d3480246ae80820
  have hBridge2 : q11EdgeS000G011082E2AtanP3 = N3.frac (26702788484054134359927321830048585824000927919203076752183890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a004c1e5163906b
  have hBridge3 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge10 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26702788484054134359927321830048585824000927919203076752183890625 : Int) * (2988951526437598492225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E2AtanP3 * (q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E2AtanP3 * (q11EdgeS000G011082E2AtanDown ^ 2)) = q11EdgeS000G011082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2AtanDown ^ 2) 3 q11EdgeS000G011082E2AtanP3 q11EdgeS000G011082E2AtanP4 q11EdgeS000G011082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2e972cd815ac8994 : q11EdgeS000G011082E2AtanP5 = N3.frac (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanP5_exact : (q11EdgeS000G011082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G011082E2AtanP5 = N3.frac (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e972cd815ac8994
  have hBridge2 : q11EdgeS000G011082E2AtanP4 = N3.frac (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d3480246ae80820
  have hBridge3 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge10 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (79813340399553931540538984484198594746201129784594356236779336726547464263434312890625 : Int) * (2988951526437598492225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E2AtanP4 * (q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E2AtanP4 * (q11EdgeS000G011082E2AtanDown ^ 2)) = q11EdgeS000G011082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2AtanDown ^ 2) 4 q11EdgeS000G011082E2AtanP4 q11EdgeS000G011082E2AtanP5 q11EdgeS000G011082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_efcfd72087bb6c64 : q11EdgeS000G011082E2AtanP6 = N3.frac (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanP6_exact : (q11EdgeS000G011082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G011082E2AtanP6 = N3.frac (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_efcfd72087bb6c64
  have hBridge2 : q11EdgeS000G011082E2AtanP5 = N3.frac (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e972cd815ac8994
  have hBridge3 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (54671304415 : Int) * (54671304415 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2988951526437598492225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E2AtanDown ^ 2) = (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanDown) := pow_two q11EdgeS000G011082E2AtanDown
  have hBridge10 : (q11EdgeS000G011082E2AtanDown ^ 2) = N3.frac (2988951526437598492225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (238558205617330370815679008041246443727831423970988773305239245156541050863195193006770990365016381337890625 : Int) * (2988951526437598492225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E2AtanP5 * (q11EdgeS000G011082E2AtanDown ^ 2)) = N3.frac (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E2AtanP5 * (q11EdgeS000G011082E2AtanDown ^ 2)) = q11EdgeS000G011082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E2AtanDown ^ 2) 5 q11EdgeS000G011082E2AtanP5 q11EdgeS000G011082E2AtanP6 q11EdgeS000G011082E2AtanP5_exact hBridge19
def q11EdgeS000G011082E2AtanSeries : QI := ⟨((16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Rat) / (99 * 2 ^ 520)), ((16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Rat) / (99 * 2 ^ 520))⟩
def q11EdgeS000G011082E2AtanShifted : QI := ⟨((16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Rat) / (99 * 2 ^ 520)), ((16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Rat) / (99 * 2 ^ 520))⟩
def q11EdgeS000G011082E2AtanPositive : QI := ⟨((49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127 : Rat) / (9441375732421875 * 2 ^ 520)), ((49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489 : Rat) / (9441375732421875 * 2 ^ 520))⟩
def q11EdgeS000G011082E2AtanValue : QI := ⟨((104530156971 : Rat) / 68719476736), ((836241255769 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2014b4e60c6d419e : q11EdgeS000G011082E2AtanSeries.lo = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_74006668e2137eb9 : q11EdgeS000G011082E2AtanSeries.hi = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanSeries_exact : atser q11EdgeS000G011082E2AtanRatio = q11EdgeS000G011082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082E2AtanRatio q11EdgeS000G011082E2AtanDown q11EdgeS000G011082E2AtanUp q11EdgeS000G011082E2AtanH0 q11EdgeS000G011082E2AtanP6 q11EdgeS000G011082E2AtanSeries
    q11EdgeS000G011082E2AtanDown_exact q11EdgeS000G011082E2AtanUp_exact q11EdgeS000G011082E2AtanH0_exact q11EdgeS000G011082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E2AtanDown = N3.frac (54671304415) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082E2AtanUp = N3.frac (1708478263) (34359738368) := rfl
  have hBridge6 : q11EdgeS000G011082E2AtanH0 = N3.frac (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e335821883ab20f8
  have hBridge7 : q11EdgeS000G011082E2AtanP6 = N3.frac (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_efcfd72087bb6c64
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (54671304415 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54671304415 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (54671304415 : Int) * (255432365980570170257350575767940250624519126153883508258028110119319623076969829767589888622240359168397855153281974703799 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (13964820637967441753407992219184583839424479008948753414422821175960465085924076538994635501742447615394415386918155325363724585972585 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanH0) = N3.frac (13964820637967441753407992219184583839424479008948753414422821175960465085924076538994635501742447615394415386918155325363724585972585) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (54671304415 : Int) * (713038912824134094981714931409691106230807957733782213098242314946506506232590387327503931189677859614487276075730315761962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38982767462748882465525860873850067549862605108668060901606405901874761643020043859584725724180091368769268414480398686466345871292724609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanP6) = N3.frac (38982767462748882465525860873850067549862605108668060901606405901874761643020043859584725724180091368769268414480398686466345871292724609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38982767462748882465525860873850067549862605108668060901606405901874761643020043859584725724180091368769268414480398686466345871292724609375 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2998674420211452497348143144142312888450969623743696992431261992451904741770772604583440440321545489905328339575415283574334297791748046875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanP6) / (13 : Rat)) = N3.frac (2998674420211452497348143144142312888450969623743696992431261992451904741770772604583440440321545489905328339575415283574334297791748046875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : ((13964820637967441753407992219184583839424479008948753414422821175960465085924076538994635501742447615394415386918155325363724585972585 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2998674420211452497348143144142312888450969623743696992431261992451904741770772604583440440321545489905328339575415283574334297791748046875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanH0) - ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanP6) / (13 : Rat))) = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt37 : ((13964820637967441753407992219184583839424479008948753414422821175960465085924076538994635501742447615394415386918155325363724585972585 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2998674420211452497348143144142312888450969623743696992431261992451904741770772604583440440321545489905328339575415283574334297791748046875 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (16882432235526078497576023578284709858047064076764764853246080061124323773630346333633756178249524547134006080155850214035220729457778853415085959801622825585 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanH0) + ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanP6) / (13 : Rat))) = N3.frac (16882432235526078497576023578284709858047064076764764853246080061124323773630346333633756178249524547134006080155850214035220729457778853415085959801622825585) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1708478263 : Int) * 1099511627776 - (54671304415 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082E2AtanUp - q11EdgeS000G011082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt47 : ((16882432235526078497576023578284709858047064076764764853246080061124323773630346333633756178249524547134006080155850214035220729457778853415085959801622825585 : Int) * 1099511627776 + (1 : Int) * ((99 * 2 ^ 520 : Nat) : Int)) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * ((99 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanH0) + ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G011082E2AtanUp - q11EdgeS000G011082E2AtanDown)) = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082E2AtanSeries.lo = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2014b4e60c6d419e
  have hBridge52 : q11EdgeS000G011082E2AtanSeries.hi = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74006668e2137eb9
  have hInt53 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt54 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt55 : (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanH0) - ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanP6) / (13 : Rat))) = q11EdgeS000G011082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt58 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt59 : (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanH0) + ((q11EdgeS000G011082E2AtanDown * q11EdgeS000G011082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G011082E2AtanUp - q11EdgeS000G011082E2AtanDown)) = q11EdgeS000G011082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6465359aa164fd30 : q11EdgeS000G011082E2AtanShifted.lo = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f144404f4203ad71 : q11EdgeS000G011082E2AtanShifted.hi = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanShifted_exact : atanS q11EdgeS000G011082E2AtanReduced = q11EdgeS000G011082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082E2AtanReduced q11EdgeS000G011082E2AtanRatio q11EdgeS000G011082E2AtanIndex q11EdgeS000G011082E2AtanSeries q11EdgeS000G011082E2AtanShifted
    q11EdgeS000G011082E2AtanIndex_exact q11EdgeS000G011082E2AtanRatio_exact q11EdgeS000G011082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E2AtanSeries.lo = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2014b4e60c6d419e
  have hBridge5 : q11EdgeS000G011082E2AtanSeries.hi = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_74006668e2137eb9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt8 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt9 : ((0 : Int) * ((99 * 2 ^ 520 : Nat) : Int) + (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * 1) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * 1 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082E2AtanSeries.lo) = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt13 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : ((0 : Int) * ((99 * 2 ^ 520 : Nat) : Int) + (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * 1) * (((99 * 2 ^ 520 : Nat) : Int) : Int) = (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * 1 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082E2AtanSeries.hi) = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082E2AtanShifted.lo = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6465359aa164fd30
  have hBridge17 : q11EdgeS000G011082E2AtanShifted.hi = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f144404f4203ad71
  have hInt18 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt19 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt20 : (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082E2AtanSeries.lo) = q11EdgeS000G011082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt24 : (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * ((99 * 2 ^ 520 : Nat) : Int) = (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082E2AtanSeries.hi) = q11EdgeS000G011082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e6b8071da9add8e3 : q11EdgeS000G011082E2AtanPositive.lo = N3.frac (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c56a9cecaea73752 : q11EdgeS000G011082E2AtanPositive.hi = N3.frac (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E2AtanPositive_exact : atanP q11EdgeS000G011082E2AtanMagnitude = q11EdgeS000G011082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082E2AtanMagnitude q11EdgeS000G011082E2AtanReduced q11EdgeS000G011082E2AtanShifted q11EdgeS000G011082E2AtanPositive
    q11EdgeS000G011082E2AtanReduced_exact q11EdgeS000G011082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E2AtanMagnitude = N3.frac (507790884175313103769) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (1 : Int) * 25249019025000000000 < (507790884175313103769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482541865150313103768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082E2AtanShifted.lo = N3.frac (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6465359aa164fd30
  have hBridge24 : q11EdgeS000G011082E2AtanShifted.hi = N3.frac (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009) (((99 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f144404f4203ad71
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((99 * 2 ^ 520 : Nat) : Int) - (16882432235835131604057306809191487983796587541033876069369912205059380312633258135776912974641434851337291785300673080216239985124428203007335500046945553009 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127 : Int) * 100000000000000000000 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082E2AtanShifted.hi) = N3.frac (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((99 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt42 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((99 * 2 ^ 520 : Nat) : Int) - (16882432235526077903838488376417115383114721536586812939954094559872319272240471828156617307636548839612798896489843212780209493525552705696894997035509544335 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) = (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489 : Int) * 200000000000000000000 * ((99 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082E2AtanShifted.lo) = N3.frac (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082E2AtanPositive.lo = N3.frac (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6b8071da9add8e3
  have hBridge46 : q11EdgeS000G011082E2AtanPositive.hi = N3.frac (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c56a9cecaea73752
  have hInt47 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082E2AtanShifted.hi) = q11EdgeS000G011082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) = (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082E2AtanShifted.lo) = q11EdgeS000G011082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082E2AtanValue_exact : atanI q11EdgeS000G011082E2AtanArgument = q11EdgeS000G011082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082E2AtanArgument q11EdgeS000G011082E2AtanMagnitude q11EdgeS000G011082E2AtanPositive q11EdgeS000G011082E2AtanValue
    q11EdgeS000G011082E2AtanMagnitude_exact q11EdgeS000G011082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E2AtanArgument = N3.frac (507790884175313103769) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (0 : Int) * 25249019025000000000 ≤ (507790884175313103769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507790884175313103769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082E2AtanPositive.lo = N3.frac (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6b8071da9add8e3
  have hBridge10 : q11EdgeS000G011082E2AtanPositive.hi = N3.frac (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489) (((9441375732421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c56a9cecaea73752
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1672482511536 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) ≤ (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15929228939209829799872443801405622128863189328145202859222760001914194885688779444584109080768174309365114563202201032406393361919737914761113313937159156045195041205911552 rfl
  have hInt13 : (49294082233998425537903184350222022400553131541963603389042882050824143128534598874328680457375435868434375434427668353855136390322889722964036290837617226502742019471084127 : Int) * 1099511627776 < ((1672482511536 : Int)+1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16477338078961974713258134197187609478081566927681138556661824542237529698717498648760264833258276846428663609660643670584857477884527476466839109197663243954804958794088447 rfl
  have hBridge14 : (rdn q11EdgeS000G011082E2AtanPositive.lo) = N3.frac (1672482511536) 1099511627776 := root129_rdn_cert (1672482511536 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1672482511538 : Int)-1) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) < (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15929291375259787247134494975368548174191681482590907640060845877643020506637184478362190294377919861055888241136535266380817315773765947902687581621896357207455529869246463 rfl
  have hInt17 : (49294082234027899195694117563804700099178685288398740942323712708971242540424430037140791129839406613962103171842461355963987949834862818826866280751687916468716071137539489 : Int) * 1099511627776 ≤ (1672482511538 : Int) * ((9441375732421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16477275642912017265996083023224683432753074773235433775823738666508704077769093614982183619648531294737889931726309436610433524030499443325264841512926042792544470130753536 rfl
  have hBridge18 : (rup q11EdgeS000G011082E2AtanPositive.hi) = N3.frac (1672482511538) 1099511627776 := root129_rup_cert (1672482511538 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082E2AtanValue.lo = N3.frac (104530156971) (68719476736) := rfl
  have hBridge20 : q11EdgeS000G011082E2AtanValue.hi = N3.frac (836241255769) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672482511536 : Int) * 68719476736 = (104530156971 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082E2AtanPositive.lo) = q11EdgeS000G011082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672482511538 : Int) * 549755813888 = (836241255769 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082E2AtanPositive.hi) = q11EdgeS000G011082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082E2 : EV := ⟨⟨((-814656797225 : Rat) / 1099511627776), ((-814656797217 : Rat) / 1099511627776)⟩, ⟨((-1978400172367 : Rat) / 2199023255552), ((-1978400172333 : Rat) / 2199023255552)⟩, ⟨((104530156971 : Rat) / 68719476736), ((836241255769 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G011082E2AtU_exact : edge q11EdgeS000G011082E2U q11EdgeS000G011082Y = q11EdgeS000G011082E2 := by
  refine q11Edge082_exact q11EdgeS000G011082E2U q11EdgeS000G011082Y q11EdgeS000G011082E2LogArgument q11EdgeS000G011082E2AtanArgument q11EdgeS000G011082E2LogValue q11EdgeS000G011082E2AtanValue q11EdgeS000G011082E2
    q11EdgeS000G011082E2LogArgument_exact q11EdgeS000G011082E2AtanArgument_exact q11EdgeS000G011082E2LogValue_exact q11EdgeS000G011082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E2U = N3.frac (507790884175313103769) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (507790884175313103769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507790884175313103769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082E2LogValue.lo = N3.frac (-1978400172367) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082E2LogValue.hi = N3.frac (-1978400172333) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1978400172367 : Int) * (2199023255552 : Int) = (-1978400172367 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.lo) = N3.frac (-1978400172367) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1978400172333 : Int) * (2199023255552 : Int) = (-1978400172333 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.hi) = N3.frac (-1978400172333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082E2AtanValue.lo = N3.frac (104530156971) (68719476736) := rfl
  have hBridge37 : q11EdgeS000G011082E2AtanValue.hi = N3.frac (836241255769) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1978400172367 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4177423427919 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4177423427919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (507790884175313103769 : Int) * (-4177423427919 : Int) * (2748992933527801330034865602560000 : Int) = (-2121257536037656357301815338726711 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.lo) - (1 : Rat))) = N3.frac (-2121257536037656357301815338726711) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (268456341164824348636217344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (104530156971 : Int) * (268456341164824348636217344 : Int) = (8247762256396923041484375 : Int) * 250019450825475481 * 68719476736 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.lo) = N3.frac (8247762256396923041484375) (268456341164824348636217344) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (268456341164824348636217344 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2121257536037656357301815338726711 : Int) * 268456341164824348636217344 + (8247762256396923041484375 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-2036800450532151865357015338726711 : Int) * 2748992933527801330034865602560000 * 268456341164824348636217344 := rfl
  have hBridge57 : ((q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.lo)) = N3.frac (-2036800450532151865357015338726711) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1978400172333 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4177423427885 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4177423427885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549798586705560266006973120512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (507790884175313103769 : Int) * (-4177423427885 : Int) * (549798586705560266006973120512000 : Int) = (-424251507204078293447970938639713 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.hi) - (1 : Rat))) = N3.frac (-424251507204078293447970938639713) (549798586705560266006973120512000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (836241255769 : Int) * (2147650729318594789089738752 : Int) = (65982098051254287516328125 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.hi) = N3.frac (65982098051254287516328125) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549798586705560266006973120512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549798586705560266006973120512000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-424251507204078293447970938639713 : Int) * 2147650729318594789089738752 + (65982098051254287516328125 : Int) * 549798586705560266006973120512000) * (549798586705560266006973120512000 : Int) = (-407360090102957195843790938639713 : Int) * 549798586705560266006973120512000 * 2147650729318594789089738752 := rfl
  have hBridge77 : ((q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.hi)) = N3.frac (-407360090102957195843790938639713) (549798586705560266006973120512000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-814656797225 : Int) * 2748992933527801330034865602560000 ≤ (-2036800450532151865357015338726711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2419489119572090900443338075275264 rfl
  have hInt80 : (-2036800450532151865357015338726711 : Int) * 1099511627776 < ((-814656797225 : Int)+1) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329503813955710429591527527284735 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.lo))) = N3.frac (-814656797225) 1099511627776 := root129_rdn_cert (-814656797225 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549798586705560266006973120512000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-814656797217 : Int)-1) * 549798586705560266006973120512000 < (-407360090102957195843790938639713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 454106464061843244531284508147711 rfl
  have hInt84 : (-407360090102957195843790938639713 : Int) * 1099511627776 ≤ (-814656797217 : Int) * 549798586705560266006973120512000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95692122643717021475688612364288 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.hi))) = N3.frac (-814656797217) 1099511627776 := root129_rup_cert (-814656797217 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082E2.g.lo = N3.frac (-814656797225) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-814656797225 : Int) * 1099511627776 = (-814656797225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.lo))) = q11EdgeS000G011082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082E2.g.hi = N3.frac (-814656797217) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-814656797217 : Int) * 1099511627776 = (-814656797217 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E2AtanValue.hi))) = q11EdgeS000G011082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082E2.l.lo = N3.frac (-1978400172367) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1978400172367 : Int) * 2199023255552 = (-1978400172367 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.lo) = q11EdgeS000G011082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082E2.l.hi = N3.frac (-1978400172333) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1978400172333 : Int) * 2199023255552 = (-1978400172333 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E2LogValue.hi) = q11EdgeS000G011082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082E2.a.lo = N3.frac (104530156971) (68719476736) := rfl
  have hInt107 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (104530156971 : Int) * 68719476736 = (104530156971 : Int) * 68719476736 := rfl
  have hBridge110 : q11EdgeS000G011082E2AtanValue.lo = q11EdgeS000G011082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082E2.a.hi = N3.frac (836241255769) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (836241255769 : Int) * 549755813888 = (836241255769 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G011082E2AtanValue.hi = q11EdgeS000G011082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082E2_exact : edge (q11EdgeS000G011082X - 2) q11EdgeS000G011082Y = q11EdgeS000G011082E2 := by
  rw [q11EdgeS000G011082E2U_exact]
  exact q11EdgeS000G011082E2AtU_exact

end Li2Lean.P0.Q11Data
end
