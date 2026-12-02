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
def q11EdgeS000G011082E0U : Rat := ((3007985392430067913769 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082E0LogArgument : Rat := ((9048613634034394480505718735349620019785361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082E0AtanArgument : Rat := ((3007985392430067913769 : Rat) / 25249019025000000000)
theorem q11EdgeS000G011082E0U_exact : q11EdgeS000G011082X = q11EdgeS000G011082E0U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082E0U = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007985392430067913769 : Int) * 1250097254127377405000 = (3007985392430067913769 : Int) * 1250097254127377405000 := rfl
  have hBridge6 : q11EdgeS000G011082X = q11EdgeS000G011082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS000G011082E0LogArgument_exact : q11EdgeS000G011082E0U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082E0LogArgument := by
  have hBridge1 : q11EdgeS000G011082E0U = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3007985392430067913769 : Int) * (3007985392430067913769 : Int) * (1562743144776808804440516743304534025000000 : Int) = (9047976121072669668555093735349620019785361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082E0U * q11EdgeS000G011082E0U) = N3.frac (9047976121072669668555093735349620019785361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0U ^ 2) = (q11EdgeS000G011082E0U * q11EdgeS000G011082E0U) := pow_two q11EdgeS000G011082E0U
  have hBridge8 : (q11EdgeS000G011082E0U ^ 2) = N3.frac (9047976121072669668555093735349620019785361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((9047976121072669668555093735349620019785361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (9048613634034394480505718735349620019785361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082E0U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (9048613634034394480505718735349620019785361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082E0LogArgument = N3.frac (9048613634034394480505718735349620019785361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9048613634034394480505718735349620019785361 : Int) * 1562743144776808804440516743304534025000000 = (9048613634034394480505718735349620019785361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082E0U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082E0AtanArgument_exact : q11EdgeS000G011082E0U / q11EdgeS000G011082Y = q11EdgeS000G011082E0AtanArgument := by
  have hBridge1 : q11EdgeS000G011082E0U = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3007985392430067913769 : Int) * 250019450825475481 * (25249019025000000000 : Int) = (3007985392430067913769 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082E0U / q11EdgeS000G011082Y) = N3.frac (3007985392430067913769) (25249019025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082E0AtanArgument = N3.frac (3007985392430067913769) (25249019025000000000) := rfl
  have hInt10 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3007985392430067913769 : Int) * 25249019025000000000 = (3007985392430067913769 : Int) * 25249019025000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082E0U / q11EdgeS000G011082Y) = q11EdgeS000G011082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082E0LogK : Int := 3
def q11EdgeS000G011082E0LogDown : Rat := ((397900317909 : Rat) / 549755813888)
def q11EdgeS000G011082E0LogUp : Rat := ((795800635819 : Rat) / 1099511627776)
def q11EdgeS000G011082E0LogY : Rat := ((-151855495979 : Rat) / 947656131797)
theorem q11EdgeS000G011082E0LogK_exact : logRed q11EdgeS000G011082E0LogArgument = q11EdgeS000G011082E0LogK := by
  have hBridge1 : q11EdgeS000G011082E0LogArgument = N3.frac (9048613634034394480505718735349620019785361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (456290591905311157905283380550424165448241 : Int) * 9048613634034394480505718735349620019785361 + (-2642019121821646425966369201826954699958367 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082E0LogArgument.num = (9048613634034394480505718735349620019785361 : Int) ∧ q11EdgeS000G011082E0LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (456290591905311157905283380550424165448241) (-2642019121821646425966369201826954699958367) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 9048613634034394480505718735349620019785361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9048613634034394480505718735349620019785361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9048613634034394480505718735349620019785361 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (9048613634034394480505718735349620019785361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (9048613634034394480505718735349620019785361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082E0LogArgument / pow2z (2 : Int)) = N3.frac (9048613634034394480505718735349620019785361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6250972579107235217762066973218136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250972579107235217762066973218136099999999 rfl
  have hInt41 : (4 : Int) * 6250972579107235217762066973218136100000000 < (9048613634034394480505718735349620019785361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2141950585674242570468888313176315659356082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G011082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G011082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9048613634034394480505718735349620019785361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G011082E0LogArgument (2) he hBridge42
theorem q11EdgeS000G011082E0LogDown_exact : rdn (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK) = q11EdgeS000G011082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogArgument = N3.frac (9048613634034394480505718735349620019785361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501945158214470435524133946436272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048613634034394480505718735349620019785361 : Int) * 1 * (12501945158214470435524133946436272200000000 : Int) = (9048613634034394480505718735349620019785361 : Int) * 1562743144776808804440516743304534025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK) = N3.frac (9048613634034394480505718735349620019785361) (12501945158214470435524133946436272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501945158214470435524133946436272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (795800635818 : Int) * 12501945158214470435524133946436272200000000 ≤ (9048613634034394480505718735349620019785361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4421651033083537723297888439561939645787136 rfl
  have hInt18 : (9048613634034394480505718735349620019785361 : Int) * 1099511627776 < ((795800635818 : Int)+1) * 12501945158214470435524133946436272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8080294125130932712226245506874332554212863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK)) = N3.frac (795800635818) 1099511627776 := root129_rdn_cert (795800635818 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082E0LogDown = N3.frac (397900317909) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795800635818 : Int) * 549755813888 = (397900317909 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK)) = q11EdgeS000G011082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082E0LogUp_exact : rup (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK) = q11EdgeS000G011082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G011082E0LogK]
  have hBridge8 : pow2z q11EdgeS000G011082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogArgument = N3.frac (9048613634034394480505718735349620019785361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12501945158214470435524133946436272200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9048613634034394480505718735349620019785361 : Int) * 1 * (12501945158214470435524133946436272200000000 : Int) = (9048613634034394480505718735349620019785361 : Int) * 1562743144776808804440516743304534025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK) = N3.frac (9048613634034394480505718735349620019785361) (12501945158214470435524133946436272200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12501945158214470435524133946436272200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((795800635819 : Int)-1) * 12501945158214470435524133946436272200000000 < (9048613634034394480505718735349620019785361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4421651033083537723297888439561939645787135 rfl
  have hInt18 : (9048613634034394480505718735349620019785361 : Int) * 1099511627776 ≤ (795800635819 : Int) * 12501945158214470435524133946436272200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8080294125130932712226245506874332554212864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK)) = N3.frac (795800635819) 1099511627776 := root129_rup_cert (795800635819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082E0LogUp = N3.frac (795800635819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (795800635819 : Int) * 1099511627776 = (795800635819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082E0LogArgument / pow2z q11EdgeS000G011082E0LogK)) = q11EdgeS000G011082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082E0LogY_exact : logCoordinate q11EdgeS000G011082E0LogDown = q11EdgeS000G011082E0LogY := by
  have hBridge1 : q11EdgeS000G011082E0LogDown = N3.frac (397900317909) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((397900317909 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-151855495979 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082E0LogDown - (1 : Rat)) = N3.frac (-151855495979) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((397900317909 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (947656131797 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082E0LogDown + (1 : Rat)) = N3.frac (947656131797) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-151855495979 : Int) * 549755813888 * (947656131797 : Int) = (-151855495979 : Int) * 549755813888 * (947656131797 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082E0LogDown - (1 : Rat)) / (q11EdgeS000G011082E0LogDown + (1 : Rat))) = N3.frac (-151855495979) (947656131797) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082E0LogDown = ((q11EdgeS000G011082E0LogDown - (1 : Rat)) / (q11EdgeS000G011082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082E0LogDown = N3.frac (-151855495979) (947656131797) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt23 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-151855495979 : Int) * 947656131797 = (-151855495979 : Int) * 947656131797 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082E0LogDown = q11EdgeS000G011082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082E0LogH0 : Rat := ((185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652 : Rat) / 184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435)
def q11EdgeS000G011082E0LogH1 : Rat := ((69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937 : Rat) / 204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715)
def q11EdgeS000G011082E0LogH2 : Rat := ((46483419194932262298737375094781021020268802165330817362112802618820325152 : Rat) / 228147238316376593733142964582093327202132002681662139964501900192977443635)
def q11EdgeS000G011082E0LogH3 : Rat := ((7406488614910700079860871635252462082885391417885 : Rat) / 50809352175596460546473927994908706804426045717903)
def q11EdgeS000G011082E0LogH4 : Rat := ((916919491853476013223388 : Rat) / 8082469297192077310042881)
def q11EdgeS000G011082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082E0LogP1 : Rat := ((23060091659028085168441 : Rat) / 898052144132453034449209)
def q11EdgeS000G011082E0LogP2 : Rat := ((531767827322776665398016617043924359342370481 : Rat) / 806497653580896199150379809442995346102000725681)
def q11EdgeS000G011082E0LogP3 : Rat := ((12262614839385449271466501690561524948494911861323711465947111190121 : Rat) / 724276947036116170581406236768550245086133341846546476077783810136436329)
def q11EdgeS000G011082E0LogP4 : Rat := ((282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361 : Rat) / 650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761)
def q11EdgeS000G011082E0LogP5 : Rat := ((6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201 : Rat) / 584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049)
def q11EdgeS000G011082E0LogP6 : Rat := ((150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641 : Rat) / 524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241)
theorem q11EdgeS000G011082E0LogH6_exact : hsum (q11EdgeS000G011082E0LogY ^ 2) 6 0 = q11EdgeS000G011082E0LogH6 := by
  have hBridge1 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt2 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge6 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge8 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082E0LogH5_exact : hsum (q11EdgeS000G011082E0LogY ^ 2) 5 1 = q11EdgeS000G011082E0LogH5 := by
  have hBridge1 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt2 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge6 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge8 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23060091659028085168441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898052144132453034449209 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH6)) = q11EdgeS000G011082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 5 0 q11EdgeS000G011082E0LogH6 q11EdgeS000G011082E0LogH5 q11EdgeS000G011082E0LogH6_exact hBridge32
theorem q11EdgeS000G011082E0LogH4_exact : hsum (q11EdgeS000G011082E0LogY ^ 2) 4 2 = q11EdgeS000G011082E0LogH4 := by
  have hBridge1 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt2 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge6 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge8 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogH4 = N3.frac (916919491853476013223388) (8082469297192077310042881) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23060091659028085168441 : Int) * (1 : Int) * (898052144132453034449209 : Int) = (2096371969002553197131 : Int) * 898052144132453034449209 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH5) = N3.frac (2096371969002553197131) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8082469297192077310042881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 898052144132453034449209 + (2096371969002553197131 : Int) * 9) * (8082469297192077310042881 : Int) = (916919491853476013223388 : Int) * 9 * 898052144132453034449209 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH5)) = N3.frac (916919491853476013223388) (8082469297192077310042881) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8082469297192077310042881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8082469297192077310042881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (916919491853476013223388 : Int) * 8082469297192077310042881 = (916919491853476013223388 : Int) * 8082469297192077310042881 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH5)) = q11EdgeS000G011082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 4 1 q11EdgeS000G011082E0LogH5 q11EdgeS000G011082E0LogH4 q11EdgeS000G011082E0LogH5_exact hBridge32
theorem q11EdgeS000G011082E0LogH3_exact : hsum (q11EdgeS000G011082E0LogY ^ 2) 3 3 = q11EdgeS000G011082E0LogH3 := by
  have hBridge1 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt2 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge6 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge8 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogH3 = N3.frac (7406488614910700079860871635252462082885391417885) (50809352175596460546473927994908706804426045717903) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E0LogH4 = N3.frac (916919491853476013223388) (8082469297192077310042881) := rfl
  have hInt19 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8082469297192077310042881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7258478882228065792353418284986958114918006531129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23060091659028085168441 : Int) * (916919491853476013223388 : Int) * (7258478882228065792353418284986958114918006531129 : Int) = (21144247526090612501064764323643423995340698108 : Int) * 898052144132453034449209 * 8082469297192077310042881 := rfl
  have hBridge23 : ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH4) = N3.frac (21144247526090612501064764323643423995340698108) (7258478882228065792353418284986958114918006531129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7258478882228065792353418284986958114918006531129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50809352175596460546473927994908706804426045717903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7258478882228065792353418284986958114918006531129 + (21144247526090612501064764323643423995340698108 : Int) * 7) * (50809352175596460546473927994908706804426045717903 : Int) = (7406488614910700079860871635252462082885391417885 : Int) * 7 * 7258478882228065792353418284986958114918006531129 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH4)) = N3.frac (7406488614910700079860871635252462082885391417885) (50809352175596460546473927994908706804426045717903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50809352175596460546473927994908706804426045717903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50809352175596460546473927994908706804426045717903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7406488614910700079860871635252462082885391417885 : Int) * 50809352175596460546473927994908706804426045717903 = (7406488614910700079860871635252462082885391417885 : Int) * 50809352175596460546473927994908706804426045717903 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH4)) = q11EdgeS000G011082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 3 2 q11EdgeS000G011082E0LogH4 q11EdgeS000G011082E0LogH3 q11EdgeS000G011082E0LogH4_exact hBridge32
theorem q11EdgeS000G011082E0LogH2_exact : hsum (q11EdgeS000G011082E0LogY ^ 2) 2 4 = q11EdgeS000G011082E0LogH2 := by
  have hBridge1 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt2 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge6 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge8 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogH2 = N3.frac (46483419194932262298737375094781021020268802165330817362112802618820325152) (228147238316376593733142964582093327202132002681662139964501900192977443635) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E0LogH3 = N3.frac (7406488614910700079860871635252462082885391417885) (50809352175596460546473927994908706804426045717903) := rfl
  have hInt19 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50809352175596460546473927994908706804426045717903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45629447663275318746628592916418665440426400536332427992900380038595488727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23060091659028085168441 : Int) * (7406488614910700079860871635252462082885391417885 : Int) * (45629447663275318746628592916418665440426400536332427992900380038595488727 : Int) = (170794306331388710421756435672471115968480325799677873842484516044967285 : Int) * 898052144132453034449209 * 50809352175596460546473927994908706804426045717903 := rfl
  have hBridge23 : ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH3) = N3.frac (170794306331388710421756435672471115968480325799677873842484516044967285) (45629447663275318746628592916418665440426400536332427992900380038595488727) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45629447663275318746628592916418665440426400536332427992900380038595488727 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228147238316376593733142964582093327202132002681662139964501900192977443635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45629447663275318746628592916418665440426400536332427992900380038595488727 + (170794306331388710421756435672471115968480325799677873842484516044967285 : Int) * 5) * (228147238316376593733142964582093327202132002681662139964501900192977443635 : Int) = (46483419194932262298737375094781021020268802165330817362112802618820325152 : Int) * 5 * 45629447663275318746628592916418665440426400536332427992900380038595488727 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH3)) = N3.frac (46483419194932262298737375094781021020268802165330817362112802618820325152) (228147238316376593733142964582093327202132002681662139964501900192977443635) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228147238316376593733142964582093327202132002681662139964501900192977443635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228147238316376593733142964582093327202132002681662139964501900192977443635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46483419194932262298737375094781021020268802165330817362112802618820325152 : Int) * 228147238316376593733142964582093327202132002681662139964501900192977443635 = (46483419194932262298737375094781021020268802165330817362112802618820325152 : Int) * 228147238316376593733142964582093327202132002681662139964501900192977443635 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH3)) = q11EdgeS000G011082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 2 3 q11EdgeS000G011082E0LogH3 q11EdgeS000G011082E0LogH2 q11EdgeS000G011082E0LogH3_exact hBridge32
theorem q11EdgeS000G011082E0LogH1_exact : hsum (q11EdgeS000G011082E0LogY ^ 2) 1 5 = q11EdgeS000G011082E0LogH1 := by
  have hBridge1 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt2 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge6 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge8 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogH1 = N3.frac (69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937) (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E0LogH2 = N3.frac (46483419194932262298737375094781021020268802165330817362112802618820325152) (228147238316376593733142964582093327202132002681662139964501900192977443635) := rfl
  have hInt19 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228147238316376593733142964582093327202132002681662139964501900192977443635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23060091659028085168441 : Int) * (46483419194932262298737375094781021020268802165330817362112802618820325152 : Int) * (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) = (1071911907260163451562917194854959390302163398066030531411620443823475081810495261916608308928032 : Int) * 898052144132453034449209 * 228147238316376593733142964582093327202132002681662139964501900192977443635 := rfl
  have hBridge23 : ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH2) = N3.frac (1071911907260163451562917194854959390302163398066030531411620443823475081810495261916608308928032) (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 + (1071911907260163451562917194854959390302163398066030531411620443823475081810495261916608308928032 : Int) * 3) * (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) = (69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937 : Int) * 3 * 204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH2)) = N3.frac (69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937) (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937 : Int) * 204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 = (69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937 : Int) * 204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH2)) = q11EdgeS000G011082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 1 4 q11EdgeS000G011082E0LogH2 q11EdgeS000G011082E0LogH1 q11EdgeS000G011082E0LogH2_exact hBridge32
theorem q11EdgeS000G011082E0LogH0_exact : hsum (q11EdgeS000G011082E0LogY ^ 2) 0 6 = q11EdgeS000G011082E0LogH0 := by
  have hBridge1 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt2 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge6 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge8 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082E0LogH0 = N3.frac (185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652) (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082E0LogH1 = N3.frac (69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937) (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715) := rfl
  have hInt19 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23060091659028085168441 : Int) * (69367950756566744894788559763143746660599625936504400771936226028568509818707123737518922664872937 : Int) * (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) = (1599631302645375744006499669979923341510130225185563967610208045587748988314149941339807765841917315223000292029507381217 : Int) * 898052144132453034449209 * 204888116547919744329676927704866361810892387615315110721573816754235104210689885426806943067834715 := rfl
  have hBridge23 : ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH1) = N3.frac (1599631302645375744006499669979923341510130225185563967610208045587748988314149941339807765841917315223000292029507381217) (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 + (1599631302645375744006499669979923341510130225185563967610208045587748988314149941339807765841917315223000292029507381217 : Int) * 1) * (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) = (185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652 : Int) * 1 * 184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH1)) = N3.frac (185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652) (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652 : Int) * 184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 = (185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652 : Int) * 184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082E0LogY ^ 2) * q11EdgeS000G011082E0LogH1)) = q11EdgeS000G011082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 0 5 q11EdgeS000G011082E0LogH1 q11EdgeS000G011082E0LogH0 q11EdgeS000G011082E0LogH1_exact hBridge32
theorem q11EdgeS000G011082E0LogP0_exact : (q11EdgeS000G011082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082E0LogP0 := by
  have hBridge1 : q11EdgeS000G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082E0LogP1_exact : (q11EdgeS000G011082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082E0LogP1 := by
  have hBridge1 : q11EdgeS000G011082E0LogP1 = N3.frac (23060091659028085168441) (898052144132453034449209) := rfl
  have hBridge2 : q11EdgeS000G011082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt4 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge8 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge10 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23060091659028085168441 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 1 * 898052144132453034449209 := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogP0 * (q11EdgeS000G011082E0LogY ^ 2)) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23060091659028085168441 : Int) * 898052144132453034449209 = (23060091659028085168441 : Int) * 898052144132453034449209 := rfl
  have hBridge19 : (q11EdgeS000G011082E0LogP0 * (q11EdgeS000G011082E0LogY ^ 2)) = q11EdgeS000G011082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 0 q11EdgeS000G011082E0LogP0 q11EdgeS000G011082E0LogP1 q11EdgeS000G011082E0LogP0_exact hBridge19
theorem q11EdgeS000G011082E0LogP2_exact : (q11EdgeS000G011082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082E0LogP2 := by
  have hBridge1 : q11EdgeS000G011082E0LogP2 = N3.frac (531767827322776665398016617043924359342370481) (806497653580896199150379809442995346102000725681) := rfl
  have hBridge2 : q11EdgeS000G011082E0LogP1 = N3.frac (23060091659028085168441) (898052144132453034449209) := rfl
  have hBridge3 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt4 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge8 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge10 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge9.trans hBridge8
  have hInt11 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (806497653580896199150379809442995346102000725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23060091659028085168441 : Int) * (23060091659028085168441 : Int) * (806497653580896199150379809442995346102000725681 : Int) = (531767827322776665398016617043924359342370481 : Int) * 898052144132453034449209 * 898052144132453034449209 := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogP1 * (q11EdgeS000G011082E0LogY ^ 2)) = N3.frac (531767827322776665398016617043924359342370481) (806497653580896199150379809442995346102000725681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (806497653580896199150379809442995346102000725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (806497653580896199150379809442995346102000725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (531767827322776665398016617043924359342370481 : Int) * 806497653580896199150379809442995346102000725681 = (531767827322776665398016617043924359342370481 : Int) * 806497653580896199150379809442995346102000725681 := rfl
  have hBridge19 : (q11EdgeS000G011082E0LogP1 * (q11EdgeS000G011082E0LogY ^ 2)) = q11EdgeS000G011082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 1 q11EdgeS000G011082E0LogP1 q11EdgeS000G011082E0LogP2 q11EdgeS000G011082E0LogP1_exact hBridge19
theorem q11EdgeS000G011082E0LogP3_exact : (q11EdgeS000G011082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082E0LogP3 := by
  have hBridge1 : q11EdgeS000G011082E0LogP3 = N3.frac (12262614839385449271466501690561524948494911861323711465947111190121) (724276947036116170581406236768550245086133341846546476077783810136436329) := rfl
  have hBridge2 : q11EdgeS000G011082E0LogP2 = N3.frac (531767827322776665398016617043924359342370481) (806497653580896199150379809442995346102000725681) := rfl
  have hBridge3 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt4 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge8 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge10 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge9.trans hBridge8
  have hInt11 : (806497653580896199150379809442995346102000725681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (724276947036116170581406236768550245086133341846546476077783810136436329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (531767827322776665398016617043924359342370481 : Int) * (23060091659028085168441 : Int) * (724276947036116170581406236768550245086133341846546476077783810136436329 : Int) = (12262614839385449271466501690561524948494911861323711465947111190121 : Int) * 806497653580896199150379809442995346102000725681 * 898052144132453034449209 := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogP2 * (q11EdgeS000G011082E0LogY ^ 2)) = N3.frac (12262614839385449271466501690561524948494911861323711465947111190121) (724276947036116170581406236768550245086133341846546476077783810136436329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (724276947036116170581406236768550245086133341846546476077783810136436329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (724276947036116170581406236768550245086133341846546476077783810136436329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12262614839385449271466501690561524948494911861323711465947111190121 : Int) * 724276947036116170581406236768550245086133341846546476077783810136436329 = (12262614839385449271466501690561524948494911861323711465947111190121 : Int) * 724276947036116170581406236768550245086133341846546476077783810136436329 := rfl
  have hBridge19 : (q11EdgeS000G011082E0LogP2 * (q11EdgeS000G011082E0LogY ^ 2)) = q11EdgeS000G011082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 2 q11EdgeS000G011082E0LogP2 q11EdgeS000G011082E0LogP3 q11EdgeS000G011082E0LogP2_exact hBridge19
theorem q11EdgeS000G011082E0LogP4_exact : (q11EdgeS000G011082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082E0LogP4 := by
  have hBridge1 : q11EdgeS000G011082E0LogP4 = N3.frac (282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361) (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761) := rfl
  have hBridge2 : q11EdgeS000G011082E0LogP3 = N3.frac (12262614839385449271466501690561524948494911861323711465947111190121) (724276947036116170581406236768550245086133341846546476077783810136436329) := rfl
  have hBridge3 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt4 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge8 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge10 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge9.trans hBridge8
  have hInt11 : (724276947036116170581406236768550245086133341846546476077783810136436329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12262614839385449271466501690561524948494911861323711465947111190121 : Int) * (23060091659028085168441 : Int) * (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 : Int) = (282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361 : Int) * 724276947036116170581406236768550245086133341846546476077783810136436329 * 898052144132453034449209 := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogP3 * (q11EdgeS000G011082E0LogY ^ 2)) = N3.frac (282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361) (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361 : Int) * 650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 = (282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361 : Int) * 650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 := rfl
  have hBridge19 : (q11EdgeS000G011082E0LogP3 * (q11EdgeS000G011082E0LogY ^ 2)) = q11EdgeS000G011082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 3 q11EdgeS000G011082E0LogP3 q11EdgeS000G011082E0LogP4 q11EdgeS000G011082E0LogP3_exact hBridge19
theorem q11EdgeS000G011082E0LogP5_exact : (q11EdgeS000G011082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082E0LogP5 := by
  have hBridge1 : q11EdgeS000G011082E0LogP5 = N3.frac (6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201) (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049) := rfl
  have hBridge2 : q11EdgeS000G011082E0LogP4 = N3.frac (282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361) (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761) := rfl
  have hBridge3 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt4 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge8 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge10 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge9.trans hBridge8
  have hInt11 : (650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (282777022175586421034203548836140817926176353305303386923866366560203242954110904260171361 : Int) * (23060091659028085168441 : Int) * (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 : Int) = (6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201 : Int) * 650438465231491251840244214936083688288547262270841621338329576997571759399015509291450612913761 * 898052144132453034449209 := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogP4 * (q11EdgeS000G011082E0LogY ^ 2)) = N3.frac (6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201) (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201 : Int) * 584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 = (6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201 : Int) * 584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 := rfl
  have hBridge19 : (q11EdgeS000G011082E0LogP4 * (q11EdgeS000G011082E0LogY ^ 2)) = q11EdgeS000G011082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 4 q11EdgeS000G011082E0LogP4 q11EdgeS000G011082E0LogP5 q11EdgeS000G011082E0LogP4_exact hBridge19
theorem q11EdgeS000G011082E0LogP6_exact : (q11EdgeS000G011082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082E0LogP6 := by
  have hBridge1 : q11EdgeS000G011082E0LogP6 = N3.frac (150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641) (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241) := rfl
  have hBridge2 : q11EdgeS000G011082E0LogP5 = N3.frac (6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201) (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049) := rfl
  have hBridge3 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hInt4 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge8 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge10 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge9.trans hBridge8
  have hInt11 : (584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6520864050436040301423545147137187985300199986998515888453151040265943907938661340936485818886319636161209218201 : Int) * (23060091659028085168441 : Int) * (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 : Int) = (150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641 : Int) * 584127658327362723474772603885818162548094223666611196599899755618445788167172710727058977083897335008474463177251665049 * 898052144132453034449209 := rfl
  have hBridge15 : (q11EdgeS000G011082E0LogP5 * (q11EdgeS000G011082E0LogY ^ 2)) = N3.frac (150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641) (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641 : Int) * 524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 = (150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641 : Int) * 524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 := rfl
  have hBridge19 : (q11EdgeS000G011082E0LogP5 * (q11EdgeS000G011082E0LogY ^ 2)) = q11EdgeS000G011082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0LogY ^ 2) 5 q11EdgeS000G011082E0LogP5 q11EdgeS000G011082E0LogP6 q11EdgeS000G011082E0LogP5_exact hBridge19
def q11EdgeS000G011082E0LogPositive : QI := ⟨((965464037161 : Rat) / 549755813888), ((482732018633 : Rat) / 274877906944)⟩
theorem q11EdgeS000G011082E0LogPositive_exact : logPos q11EdgeS000G011082E0LogArgument q11EdgeS000G011082E0LogK = q11EdgeS000G011082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082E0LogArgument q11EdgeS000G011082E0LogK q11EdgeS000G011082E0LogDown q11EdgeS000G011082E0LogUp q11EdgeS000G011082E0LogY q11EdgeS000G011082E0LogH0 q11EdgeS000G011082E0LogP6 q11EdgeS000G011082E0LogPositive
    q11EdgeS000G011082E0LogDown_exact q11EdgeS000G011082E0LogUp_exact q11EdgeS000G011082E0LogY_exact q11EdgeS000G011082E0LogH0_exact q11EdgeS000G011082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E0LogDown = N3.frac (397900317909) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082E0LogUp = N3.frac (795800635819) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082E0LogY = N3.frac (-151855495979) (947656131797) := rfl
  have hBridge7 : q11EdgeS000G011082E0LogH0 = N3.frac (185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652) (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435) := rfl
  have hBridge8 : q11EdgeS000G011082E0LogP6 = N3.frac (150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641) (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (397900317909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 397900317908 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (947656131797 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 947656131796 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-151855495979 : Int) * 1 < (0 : Int) * 947656131797 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151855495978 rfl
  have hBridge16 : q11EdgeS000G011082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G011082E0LogY) = N3.frac (151855495979) (947656131797) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-151855495979) (947656131797))
  have hInt18 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-151855495979 : Int) * (185599843675764633638559869894012644544159810680168090896578631065398172260973553820363385547269577842892456192863781871652 : Int) * (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 : Int) = (-28184356315008104903250736462041000299750816418675666782189502814608896633810218840793532182292222092550382875124859676505383380087308 : Int) * 947656131797 * 184000212373119257894553370224032721202649680454982526928968423019810423272659403879023577781427660527669455900834274490435 := rfl
  have hBridge22 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0) = N3.frac (-28184356315008104903250736462041000299750816418675666782189502814608896633810218840793532182292222092550382875124859676505383380087308) (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-28184356315008104903250736462041000299750816418675666782189502814608896633810218840793532182292222092550382875124859676505383380087308 : Int) * (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 : Int) = (-56368712630016209806501472924082000599501632837351333564379005629217793267620437681587064364584444185100765750249719353010766760174616 : Int) * 1 * 174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) = N3.frac (-56368712630016209806501472924082000599501632837351333564379005629217793267620437681587064364584444185100765750249719353010766760174616) (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (497118701632204048392530468295149586103947306175567280951798707786302434736976119692697542864049061332933160827623021928263681442411169621120844802787575077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151855495979 : Int) * (150371722699116227833082296985070741066076872384718622233283322044648087767121271679845526981728460243955045578002944480982417007994641 : Int) * (497118701632204048392530468295149586103947306175567280951798707786302434736976119692697542864049061332933160827623021928263681442411169621120844802787575077 : Int) = (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539 : Int) * 947656131797 * 524577096007957028533368626044434667564592452498560468143529601325303241752265343615596851979231663204936860428847206145994383002681851870996241 := rfl
  have hBridge32 : ((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) = N3.frac (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539) (497118701632204048392530468295149586103947306175567280951798707786302434736976119692697542864049061332933160827623021928263681442411169621120844802787575077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (947656131797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-151855495979 : Int) * (-151855495979 : Int) * (898052144132453034449209 : Int) = (23060091659028085168441 : Int) * 947656131797 * 947656131797 := rfl
  have hBridge37 : (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) = N3.frac (23060091659028085168441) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G011082E0LogY ^ 2) = (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogY) := pow_two q11EdgeS000G011082E0LogY
  have hBridge39 : (q11EdgeS000G011082E0LogY ^ 2) = N3.frac (23060091659028085168441) (898052144132453034449209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 898052144132453034449209 - (23060091659028085168441 : Int) * 1) * (898052144132453034449209 : Int) = (874992052473424949280768 : Int) * 1 * 898052144132453034449209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2)) = N3.frac (874992052473424949280768) (898052144132453034449209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (497118701632204048392530468295149586103947306175567280951798707786302434736976119692697542864049061332933160827623021928263681442411169621120844802787575077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (898052144132453034449209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (484353738149899949827037130710501998901280675673642870493691381510493729572407277477415718935003964670128469145597235947793872122318647978867717861963464704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (874992052473424949280768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539 : Int) * 898052144132453034449209 * (484353738149899949827037130710501998901280675673642870493691381510493729572407277477415718935003964670128469145597235947793872122318647978867717861963464704 : Int) = (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539 : Int) * 497118701632204048392530468295149586103947306175567280951798707786302434736976119692697542864049061332933160827623021928263681442411169621120844802787575077 * (874992052473424949280768 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))) = N3.frac (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539) (484353738149899949827037130710501998901280675673642870493691381510493729572407277477415718935003964670128469145597235947793872122318647978867717861963464704) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (484353738149899949827037130710501998901280675673642870493691381510493729572407277477415718935003964670128469145597235947793872122318647978867717861963464704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539 : Int) * (242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 : Int) = (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539 : Int) * 1 * 484353738149899949827037130710501998901280675673642870493691381510493729572407277477415718935003964670128469145597235947793872122318647978867717861963464704 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2)))) = N3.frac (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539) (242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS000G011082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G011082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G011082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G011082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((795800635819 : Int) * 549755813888 - (397900317909 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G011082E0LogUp - q11EdgeS000G011082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (795800635818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (397900317909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (795800635818 : Int) = (1 : Int) * 1099511627776 * (397900317909 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G011082E0LogUp - q11EdgeS000G011082E0LogDown) / q11EdgeS000G011082E0LogDown) = N3.frac (1) (795800635818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-56368712630016209806501472924082000599501632837351333564379005629217793267620437681587064364584444185100765750249719353010766760174616 : Int) * 242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 - (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539 : Int) * 174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695) * (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) = (-8220362595634743637451025712966429180344773751229021382809718675274642472797759951169289370456687007722363836546913772071903910265296426023146260911598527443 : Int) * 174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 * 242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) = N3.frac (-8220362595634743637451025712966429180344773751229021382809718675274642472797759951169289370456687007722363836546913772071903910265296426023146260911598527443) (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G011082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8220362595634743637451025712966429180344773751229021382809718675274642472797759951169289370456687007722363836546913772071903910265296426023146260911598527443 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960) * (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 : Int) = (4258810502352550586624966020484416834507968533910093593617760490775210097359243352126883692623119984418816963078184482584398776530125576445776712977319576274258197189886621 : Int) * 25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) + ((q11EdgeS000G011082E0LogK : Rat) * L2.lo)) = N3.frac (4258810502352550586624966020484416834507968533910093593617760490775210097359243352126883692623119984418816963078184482584398776530125576445776712977319576274258197189886621) (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-56368712630016209806501472924082000599501632837351333564379005629217793267620437681587064364584444185100765750249719353010766760174616 : Int) * 242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 + (22834772531690947362560276632992493742990186667722534879592775510718819750390123359984148997915002201045776782827187866481985667927231417229048539 : Int) * 174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695) * (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) = (-8220362590839441405795926766828771087416350065201082182587986350560159615546807803587363464860015718160213374327300647678194458304079435758427663293498334253 : Int) * 174368929507336693599319701341476487860858741926866856464730601542512715218829676109071420669707091923830500466412284588762545375861695 * 242176869074949974913518565355250999450640337836821435246845690755246864786203638738707859467501982335064234572798617973896936061159323989433858930981732352 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) = N3.frac (-8220362590839441405795926766828771087416350065201082182587986350560159615546807803587363464860015718160213374327300647678194458304079435758427663293498334253) (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (795800635818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8220362590839441405795926766828771087416350065201082182587986350560159615546807803587363464860015718160213374327300647678194458304079435758427663293498334253 : Int) * 795800635818 + (1 : Int) * 25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960) * (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) = (-8220362590807487961543231705876457459891651234535894799332451537876966266807586501591457973989285722183481624878250291516037508596927224921135204292148927533 : Int) * 25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 * 795800635818 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) + ((q11EdgeS000G011082E0LogUp - q11EdgeS000G011082E0LogDown) / q11EdgeS000G011082E0LogDown)) = N3.frac (-8220362590807487961543231705876457459891651234535894799332451537876966266807586501591457973989285722183481624878250291516037508596927224921135204292148927533) (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G011082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8220362590807487961543231705876457459891651234535894799332451537876966266807586501591457973989285722183481624878250291516037508596927224921135204292148927533 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960) * (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 : Int) = (4258810502812913562316196767788244212070575427905381550647505482441648672921999875465748415721403316455939230553401024350700087599499733947358724341180163105033616955669859 : Int) * 25428571252869747365919449362301354942317235472866250700918797529300920802551382067564325244087708145181744630143854887259178286421729018890555187753081896960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) + ((q11EdgeS000G011082E0LogUp - q11EdgeS000G011082E0LogDown) / q11EdgeS000G011082E0LogDown)) + ((q11EdgeS000G011082E0LogK : Rat) * L2.hi)) = N3.frac (4258810502812913562316196767788244212070575427905381550647505482441648672921999875465748415721403316455939230553401024350700087599499733947358724341180163105033616955669859) (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1930928074322 : Int) * 2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 ≤ (4258810502352550586624966020484416834507968533910093593617760490775210097359243352126883692623119984418816963078184482584398776530125576445776712977319576274258197189886621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1325240631939785818730088172497658958175091421246845594177596539898224988064017844454426132239182532630283033799548232365461137517673858844253040784507799163427620594384896 rfl
  have hInt115 : (4258810502352550586624966020484416834507968533910093593617760490775210097359243352126883692623119984418816963078184482584398776530125576445776712977319576274258197189886621 : Int) * 1099511627776 < ((1930928074322 : Int)+1) * 2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099816898737031824046348572411756758217162022744457916575920375356455722018168097963131130571305991347163010182371522355148363979759710004409830361988200836572379405615103 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) + ((q11EdgeS000G011082E0LogK : Rat) * L2.lo))) = N3.frac (1930928074322) 1099511627776 := root129_rdn_cert (1930928074322 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1930928074532 : Int)-1) * 2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 < (4258810502812913562316196767788244212070575427905381550647505482441648672921999875465748415721403316455939230553401024350700087599499733947358724341180163105033616955669859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662661490553136215306971625205019598952663334688869684041994297395156798764842016841970644232475391755461417125764212528582500707096579312196617003314638129440301550403583 rfl
  have hInt119 : (4258810502812913562316196767788244212070575427905381550647505482441648672921999875465748415721403316455939230553401024350700087599499733947358724341180163105033616955669859 : Int) * 1099511627776 ≤ (1930928074532 : Int) * 2425057530676817642776436744909415716392253443991303510753516915254680710082185942417557262810488523977446043981919754720609501497433568848662871146496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1762396040123681427469465119704396117439590109302433826711522617859523911317343925575586618578013132221984626856155542192027000790336989536466254143181361870559698449596416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) + ((q11EdgeS000G011082E0LogUp - q11EdgeS000G011082E0LogDown) / q11EdgeS000G011082E0LogDown)) + ((q11EdgeS000G011082E0LogK : Rat) * L2.hi))) = N3.frac (1930928074532) 1099511627776 := root129_rup_cert (1930928074532 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G011082E0LogPositive.lo = N3.frac (965464037161) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G011082E0LogPositive.hi = N3.frac (482732018633) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1930928074322 : Int) * 549755813888 = (965464037161 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) + ((q11EdgeS000G011082E0LogK : Rat) * L2.lo))) = q11EdgeS000G011082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1930928074532 : Int) * 274877906944 = (482732018633 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G011082E0LogY * q11EdgeS000G011082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS000G011082E0LogY) * q11EdgeS000G011082E0LogP6) / ((1 : Rat) - (q11EdgeS000G011082E0LogY ^ 2))))) + ((q11EdgeS000G011082E0LogUp - q11EdgeS000G011082E0LogDown) / q11EdgeS000G011082E0LogDown)) + ((q11EdgeS000G011082E0LogK : Rat) * L2.hi))) = q11EdgeS000G011082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G011082E0LogValue : QI := ⟨((965464037161 : Rat) / 549755813888), ((482732018633 : Rat) / 274877906944)⟩
theorem q11EdgeS000G011082E0LogValue_exact : logI q11EdgeS000G011082E0LogArgument = q11EdgeS000G011082E0LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082E0LogArgument q11EdgeS000G011082E0LogK q11EdgeS000G011082E0LogPositive q11EdgeS000G011082E0LogValue q11EdgeS000G011082E0LogK_exact q11EdgeS000G011082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E0LogArgument = N3.frac (9048613634034394480505718735349620019785361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (9048613634034394480505718735349620019785361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9048613634034394480505718735349620019785360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082E0LogPositive.lo = N3.frac (965464037161) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G011082E0LogPositive.hi = N3.frac (482732018633) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G011082E0LogValue.lo = N3.frac (965464037161) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G011082E0LogValue.hi = N3.frac (482732018633) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (965464037161 : Int) * 549755813888 = (965464037161 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G011082E0LogPositive.lo = q11EdgeS000G011082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (482732018633 : Int) * 274877906944 = (482732018633 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G011082E0LogPositive.hi = q11EdgeS000G011082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082E0AtanMagnitude : Rat := ((3007985392430067913769 : Rat) / 25249019025000000000)
def q11EdgeS000G011082E0AtanReduced : Rat := ((25249019025000000000 : Rat) / 3007985392430067913769)
def q11EdgeS000G011082E0AtanRatio : Rat := ((25249019025000000000 : Rat) / 3007985392430067913769)
def q11EdgeS000G011082E0AtanDown : Rat := ((576831051 : Rat) / 68719476736)
def q11EdgeS000G011082E0AtanUp : Rat := ((9229296817 : Rat) / 1099511627776)
def q11EdgeS000G011082E0AtanIndex : Nat := 0
theorem q11EdgeS000G011082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082E0AtanArgument = q11EdgeS000G011082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082E0AtanArgument = N3.frac (3007985392430067913769) (25249019025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (0 : Int) * 25249019025000000000 ≤ (3007985392430067913769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007985392430067913769 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082E0AtanMagnitude = N3.frac (3007985392430067913769) (25249019025000000000) := rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007985392430067913769 : Int) * 25249019025000000000 = (3007985392430067913769 : Int) * 25249019025000000000 := rfl
  have hBridge11 : q11EdgeS000G011082E0AtanArgument = q11EdgeS000G011082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082E0AtanMagnitude = q11EdgeS000G011082E0AtanReduced := by
  have hBridge1 : q11EdgeS000G011082E0AtanMagnitude = N3.frac (3007985392430067913769) (25249019025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt5 : (1 : Int) * 25249019025000000000 < (3007985392430067913769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982736373405067913768 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (25249019025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 25249019025000000000 * (3007985392430067913769 : Int) = (25249019025000000000 : Int) * 1 * (3007985392430067913769 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082E0AtanMagnitude) = N3.frac (25249019025000000000) (3007985392430067913769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082E0AtanReduced = N3.frac (25249019025000000000) (3007985392430067913769) := rfl
  have hInt14 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (25249019025000000000 : Int) * 3007985392430067913769 = (25249019025000000000 : Int) * 3007985392430067913769 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082E0AtanMagnitude) = q11EdgeS000G011082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082E0AtanIndex_exact : atIdx q11EdgeS000G011082E0AtanReduced = q11EdgeS000G011082E0AtanIndex := by
  have hBridge1 : q11EdgeS000G011082E0AtanReduced = N3.frac (25249019025000000000) (3007985392430067913769) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3007985392430067913769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3007985392430067913768 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (25249019025000000000 : Int) * 8 < (1 : Int) * 3007985392430067913769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2805993240230067913768 rfl
  have hBridge13 : q11EdgeS000G011082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082E0AtanIndex]
theorem q11EdgeS000G011082E0AtanRatio_exact : (q11EdgeS000G011082E0AtanReduced - (q11EdgeS000G011082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082E0AtanReduced * ((q11EdgeS000G011082E0AtanIndex : Rat) / 4)) = q11EdgeS000G011082E0AtanRatio := by
  have hBridge1 : q11EdgeS000G011082E0AtanReduced = N3.frac (25249019025000000000) (3007985392430067913769) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((25249019025000000000 : Int) * 1 - (0 : Int) * 3007985392430067913769) * (3007985392430067913769 : Int) = (25249019025000000000 : Int) * 3007985392430067913769 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082E0AtanReduced - ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (25249019025000000000) (3007985392430067913769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25249019025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3007985392430067913769 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082E0AtanReduced * ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082E0AtanReduced * ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (25249019025000000000 : Int) * 1 * (3007985392430067913769 : Int) = (25249019025000000000 : Int) * 3007985392430067913769 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082E0AtanReduced - ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082E0AtanReduced * ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25249019025000000000) (3007985392430067913769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082E0AtanRatio = N3.frac (25249019025000000000) (3007985392430067913769) := rfl
  have hInt35 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3007985392430067913769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (25249019025000000000 : Int) * 3007985392430067913769 = (25249019025000000000 : Int) * 3007985392430067913769 := rfl
  have hBridge38 : ((q11EdgeS000G011082E0AtanReduced - ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082E0AtanReduced * ((q11EdgeS000G011082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082E0AtanDown_exact : rdn q11EdgeS000G011082E0AtanRatio = q11EdgeS000G011082E0AtanDown := by
  have hBridge1 : q11EdgeS000G011082E0AtanRatio = N3.frac (25249019025000000000) (3007985392430067913769) := rfl
  have hInt2 : 0 < (3007985392430067913769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9229296816 : Int) * 3007985392430067913769 ≤ (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2995606139188005740496 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 < ((9229296816 : Int)+1) * 3007985392430067913769 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12379253242062173272 rfl
  have hBridge5 : (rdn q11EdgeS000G011082E0AtanRatio) = N3.frac (9229296816) 1099511627776 := root129_rdn_cert (9229296816 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9229296816 : Int) * 68719476736 = (576831051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082E0AtanRatio) = q11EdgeS000G011082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082E0AtanUp_exact : rup q11EdgeS000G011082E0AtanRatio = q11EdgeS000G011082E0AtanUp := by
  have hBridge1 : q11EdgeS000G011082E0AtanRatio = N3.frac (25249019025000000000) (3007985392430067913769) := rfl
  have hInt2 : 0 < (3007985392430067913769 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9229296817 : Int)-1) * 3007985392430067913769 < (25249019025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2995606139188005740495 rfl
  have hInt4 : (25249019025000000000 : Int) * 1099511627776 ≤ (9229296817 : Int) * 3007985392430067913769 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12379253242062173273 rfl
  have hBridge5 : (rup q11EdgeS000G011082E0AtanRatio) = N3.frac (9229296817) 1099511627776 := root129_rup_cert (9229296817 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082E0AtanUp = N3.frac (9229296817) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9229296817 : Int) * 1099511627776 = (9229296817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082E0AtanRatio) = q11EdgeS000G011082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082E0AtanH0 : Rat := ((904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437 : Rat) / (385 * 2 ^ 360))
def q11EdgeS000G011082E0AtanH1 : Rat := ((191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569 : Rat) / (1155 * 2 ^ 288))
def q11EdgeS000G011082E0AtanH2 : Rat := ((8108638368879080011088594457854475985630883081518174911033149805797 : Rat) / (385 * 2 ^ 216))
def q11EdgeS000G011082E0AtanH3 : Rat := ((245294754681286927206228462624266998794775895 : Rat) / (77 * 2 ^ 144))
def q11EdgeS000G011082E0AtanH4 : Rat := ((51943036705013517469247 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G011082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082E0AtanP1 : Rat := ((332734061397764601 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G011082E0AtanP2 : Rat := ((110711955614251383183765999808689201 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G011082E0AtanP3 : Rat := ((36837638636818909052433981735859173526844597368773801 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G011082E0AtanP4 : Rat := ((12257137115931968364762477945868942955696006948517125458531821814018401 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G011082E0AtanP5 : Rat := ((4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G011082E0AtanP6 : Rat := ((1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G011082E0AtanH6_exact : hsum (-q11EdgeS000G011082E0AtanDown ^ 2) 6 0 = q11EdgeS000G011082E0AtanH6 := by
  have hBridge1 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge8 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (-332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082E0AtanH5_exact : hsum (-q11EdgeS000G011082E0AtanDown ^ 2) 5 1 = q11EdgeS000G011082E0AtanH5 := by
  have hBridge1 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge8 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (-332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-332734061397764601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH6)) = q11EdgeS000G011082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E0AtanDown ^ 2) 5 0 q11EdgeS000G011082E0AtanH6 q11EdgeS000G011082E0AtanH5 q11EdgeS000G011082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2903eb17209b7436 : q11EdgeS000G011082E0AtanH4 = N3.frac (51943036705013517469247) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanH4_exact : hsum (-q11EdgeS000G011082E0AtanDown ^ 2) 4 2 = q11EdgeS000G011082E0AtanH4 := by
  have hBridge1 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge8 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (-332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E0AtanH4 = N3.frac (51943036705013517469247) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2903eb17209b7436
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-332734061397764601 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-332734061397764601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH5) = N3.frac (-332734061397764601) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-332734061397764601 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51943036705013517469247 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH5)) = N3.frac (51943036705013517469247) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51943036705013517469247 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51943036705013517469247 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH5)) = q11EdgeS000G011082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E0AtanDown ^ 2) 4 1 q11EdgeS000G011082E0AtanH5 q11EdgeS000G011082E0AtanH4 q11EdgeS000G011082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b14756b1352a6c66 : q11EdgeS000G011082E0AtanH3 = N3.frac (245294754681286927206228462624266998794775895) (((77 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanH3_exact : hsum (-q11EdgeS000G011082E0AtanDown ^ 2) 3 3 = q11EdgeS000G011082E0AtanH3 := by
  have hBridge1 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge8 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (-332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E0AtanH3 = N3.frac (245294754681286927206228462624266998794775895) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b14756b1352a6c66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E0AtanH4 = N3.frac (51943036705013517469247) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_2903eb17209b7436
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-332734061397764601 : Int) * (51943036705013517469247 : Int) * (((11 * 2 ^ 144 : Nat) : Int) : Int) = (-1920357507132478666348339266425395858383 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH4) = N3.frac (-1920357507132478666348339266425395858383) (((11 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 144 : Nat) : Int) + (-1920357507132478666348339266425395858383 : Int) * 7) * (((77 * 2 ^ 144 : Nat) : Int) : Int) = (245294754681286927206228462624266998794775895 : Int) * 7 * ((11 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH4)) = N3.frac (245294754681286927206228462624266998794775895) (((77 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (245294754681286927206228462624266998794775895 : Int) * ((77 * 2 ^ 144 : Nat) : Int) = (245294754681286927206228462624266998794775895 : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH4)) = q11EdgeS000G011082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E0AtanDown ^ 2) 3 2 q11EdgeS000G011082E0AtanH4 q11EdgeS000G011082E0AtanH3 q11EdgeS000G011082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c1df0e3d657aa89f : q11EdgeS000G011082E0AtanH2 = N3.frac (8108638368879080011088594457854475985630883081518174911033149805797) (((385 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanH2_exact : hsum (-q11EdgeS000G011082E0AtanDown ^ 2) 2 4 = q11EdgeS000G011082E0AtanH2 := by
  have hBridge1 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge8 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (-332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E0AtanH2 = N3.frac (8108638368879080011088594457854475985630883081518174911033149805797) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c1df0e3d657aa89f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E0AtanH3 = N3.frac (245294754681286927206228462624266998794775895) (((77 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_b14756b1352a6c66
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-332734061397764601 : Int) * (245294754681286927206228462624266998794775895 : Int) * (((77 * 2 ^ 216 : Nat) : Int) : Int) = (-81617919964672930218734757629460584807852864821331109759092895 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((77 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH3) = N3.frac (-81617919964672930218734757629460584807852864821331109759092895) (((77 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 216 : Nat) : Int) + (-81617919964672930218734757629460584807852864821331109759092895 : Int) * 5) * (((385 * 2 ^ 216 : Nat) : Int) : Int) = (8108638368879080011088594457854475985630883081518174911033149805797 : Int) * 5 * ((77 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH3)) = N3.frac (8108638368879080011088594457854475985630883081518174911033149805797) (((385 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (8108638368879080011088594457854475985630883081518174911033149805797 : Int) * ((385 * 2 ^ 216 : Nat) : Int) = (8108638368879080011088594457854475985630883081518174911033149805797 : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH3)) = q11EdgeS000G011082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E0AtanDown ^ 2) 2 3 q11EdgeS000G011082E0AtanH3 q11EdgeS000G011082E0AtanH2 q11EdgeS000G011082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8138de921b0c42a4 : q11EdgeS000G011082E0AtanH1 = N3.frac (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569) (((1155 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanH1_exact : hsum (-q11EdgeS000G011082E0AtanDown ^ 2) 1 5 = q11EdgeS000G011082E0AtanH1 := by
  have hBridge1 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge8 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (-332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E0AtanH1 = N3.frac (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8138de921b0c42a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E0AtanH2 = N3.frac (8108638368879080011088594457854475985630883081518174911033149805797) (((385 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c1df0e3d657aa89f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-332734061397764601 : Int) * (8108638368879080011088594457854475985630883081518174911033149805797 : Int) * (((385 * 2 ^ 288 : Nat) : Int) : Int) = (-2698020176882881615483911142601743491905238331218286325654100958239508481893071191997 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((385 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH2) = N3.frac (-2698020176882881615483911142601743491905238331218286325654100958239508481893071191997) (((385 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 288 : Nat) : Int) + (-2698020176882881615483911142601743491905238331218286325654100958239508481893071191997 : Int) * 3) * (((1155 * 2 ^ 288 : Nat) : Int) : Int) = (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569 : Int) * 3 * ((385 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH2)) = N3.frac (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569) (((1155 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) = (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569 : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH2)) = q11EdgeS000G011082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E0AtanDown ^ 2) 1 4 q11EdgeS000G011082E0AtanH2 q11EdgeS000G011082E0AtanH1 q11EdgeS000G011082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a134d04a65dd7282 : q11EdgeS000G011082E0AtanH0 = N3.frac (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437) (((385 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanH0_exact : hsum (-q11EdgeS000G011082E0AtanDown ^ 2) 0 6 = q11EdgeS000G011082E0AtanH0 := by
  have hBridge1 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge8 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (-332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082E0AtanH0 = N3.frac (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a134d04a65dd7282
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082E0AtanH1 = N3.frac (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569) (((1155 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_8138de921b0c42a4
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-332734061397764601 : Int) * (191461351957237208584975713803098218208199902341985216355601668800991687824379670366650569 : Int) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (-21235237745812794340324686725078421307286017445149240307753892830038512340870236546239313482410998761569323 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1155 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH1) = N3.frac (-21235237745812794340324686725078421307286017445149240307753892830038512340870236546239313482410998761569323) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 360 : Nat) : Int) + (-21235237745812794340324686725078421307286017445149240307753892830038512340870236546239313482410998761569323 : Int) * 1) * (((385 * 2 ^ 360 : Nat) : Int) : Int) = (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437 : Int) * 1 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH1)) = N3.frac (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437) (((385 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437 : Int) * ((385 * 2 ^ 360 : Nat) : Int) = (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437 : Int) * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082E0AtanDown ^ 2)) * q11EdgeS000G011082E0AtanH1)) = q11EdgeS000G011082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082E0AtanDown ^ 2) 0 5 q11EdgeS000G011082E0AtanH1 q11EdgeS000G011082E0AtanH0 q11EdgeS000G011082E0AtanH1_exact hBridge33
theorem q11EdgeS000G011082E0AtanP0_exact : (q11EdgeS000G011082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082E0AtanP0 := by
  have hBridge1 : q11EdgeS000G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_41a75647cb1bcf5e : q11EdgeS000G011082E0AtanP1 = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanP1_exact : (q11EdgeS000G011082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082E0AtanP1 := by
  have hBridge1 : q11EdgeS000G011082E0AtanP1 = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_41a75647cb1bcf5e
  have hBridge2 : q11EdgeS000G011082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge10 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (332734061397764601 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0AtanP0 * (q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332734061397764601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (332734061397764601 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E0AtanP0 * (q11EdgeS000G011082E0AtanDown ^ 2)) = q11EdgeS000G011082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0AtanDown ^ 2) 0 q11EdgeS000G011082E0AtanP0 q11EdgeS000G011082E0AtanP1 q11EdgeS000G011082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6d32a773cb6f4848 : q11EdgeS000G011082E0AtanP2 = N3.frac (110711955614251383183765999808689201) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanP2_exact : (q11EdgeS000G011082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082E0AtanP2 := by
  have hBridge1 : q11EdgeS000G011082E0AtanP2 = N3.frac (110711955614251383183765999808689201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6d32a773cb6f4848
  have hBridge2 : q11EdgeS000G011082E0AtanP1 = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_41a75647cb1bcf5e
  have hBridge3 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge10 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (332734061397764601 : Int) * (332734061397764601 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (110711955614251383183765999808689201 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0AtanP1 * (q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (110711955614251383183765999808689201) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110711955614251383183765999808689201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (110711955614251383183765999808689201 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E0AtanP1 * (q11EdgeS000G011082E0AtanDown ^ 2)) = q11EdgeS000G011082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0AtanDown ^ 2) 1 q11EdgeS000G011082E0AtanP1 q11EdgeS000G011082E0AtanP2 q11EdgeS000G011082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2af3e55b7561b56a : q11EdgeS000G011082E0AtanP3 = N3.frac (36837638636818909052433981735859173526844597368773801) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanP3_exact : (q11EdgeS000G011082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082E0AtanP3 := by
  have hBridge1 : q11EdgeS000G011082E0AtanP3 = N3.frac (36837638636818909052433981735859173526844597368773801) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2af3e55b7561b56a
  have hBridge2 : q11EdgeS000G011082E0AtanP2 = N3.frac (110711955614251383183765999808689201) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_6d32a773cb6f4848
  have hBridge3 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge10 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110711955614251383183765999808689201 : Int) * (332734061397764601 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (36837638636818909052433981735859173526844597368773801 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0AtanP2 * (q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (36837638636818909052433981735859173526844597368773801) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (36837638636818909052433981735859173526844597368773801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (36837638636818909052433981735859173526844597368773801 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E0AtanP2 * (q11EdgeS000G011082E0AtanDown ^ 2)) = q11EdgeS000G011082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0AtanDown ^ 2) 2 q11EdgeS000G011082E0AtanP2 q11EdgeS000G011082E0AtanP3 q11EdgeS000G011082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f22962ca747ad278 : q11EdgeS000G011082E0AtanP4 = N3.frac (12257137115931968364762477945868942955696006948517125458531821814018401) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanP4_exact : (q11EdgeS000G011082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082E0AtanP4 := by
  have hBridge1 : q11EdgeS000G011082E0AtanP4 = N3.frac (12257137115931968364762477945868942955696006948517125458531821814018401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f22962ca747ad278
  have hBridge2 : q11EdgeS000G011082E0AtanP3 = N3.frac (36837638636818909052433981735859173526844597368773801) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2af3e55b7561b56a
  have hBridge3 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge10 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (36837638636818909052433981735859173526844597368773801 : Int) * (332734061397764601 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (12257137115931968364762477945868942955696006948517125458531821814018401 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0AtanP3 * (q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (12257137115931968364762477945868942955696006948517125458531821814018401) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12257137115931968364762477945868942955696006948517125458531821814018401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (12257137115931968364762477945868942955696006948517125458531821814018401 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E0AtanP3 * (q11EdgeS000G011082E0AtanDown ^ 2)) = q11EdgeS000G011082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0AtanDown ^ 2) 3 q11EdgeS000G011082E0AtanP3 q11EdgeS000G011082E0AtanP4 q11EdgeS000G011082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8cb52d09adc8f57a : q11EdgeS000G011082E0AtanP5 = N3.frac (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanP5_exact : (q11EdgeS000G011082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082E0AtanP5 := by
  have hBridge1 : q11EdgeS000G011082E0AtanP5 = N3.frac (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8cb52d09adc8f57a
  have hBridge2 : q11EdgeS000G011082E0AtanP4 = N3.frac (12257137115931968364762477945868942955696006948517125458531821814018401) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_f22962ca747ad278
  have hBridge3 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge10 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12257137115931968364762477945868942955696006948517125458531821814018401 : Int) * (332734061397764601 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0AtanP4 * (q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E0AtanP4 * (q11EdgeS000G011082E0AtanDown ^ 2)) = q11EdgeS000G011082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0AtanDown ^ 2) 4 q11EdgeS000G011082E0AtanP4 q11EdgeS000G011082E0AtanP5 q11EdgeS000G011082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_160ef92f3a93c6b5 : q11EdgeS000G011082E0AtanP6 = N3.frac (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanP6_exact : (q11EdgeS000G011082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082E0AtanP6 := by
  have hBridge1 : q11EdgeS000G011082E0AtanP6 = N3.frac (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_160ef92f3a93c6b5
  have hBridge2 : q11EdgeS000G011082E0AtanP5 = N3.frac (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8cb52d09adc8f57a
  have hBridge3 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (576831051 : Int) * (576831051 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (332734061397764601 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082E0AtanDown ^ 2) = (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanDown) := pow_two q11EdgeS000G011082E0AtanDown
  have hBridge10 : (q11EdgeS000G011082E0AtanDown ^ 2) = N3.frac (332734061397764601) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4078367013693326888051918727106281063335935166528503963033922119586581443112586480423001 : Int) * (332734061397764601 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082E0AtanP5 * (q11EdgeS000G011082E0AtanDown ^ 2)) = N3.frac (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082E0AtanP5 * (q11EdgeS000G011082E0AtanDown ^ 2)) = q11EdgeS000G011082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082E0AtanDown ^ 2) 5 q11EdgeS000G011082E0AtanP5 q11EdgeS000G011082E0AtanP6 q11EdgeS000G011082E0AtanP5_exact hBridge19
def q11EdgeS000G011082E0AtanSeries : QI := ⟨((32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Rat) / (5005 * 2 ^ 468)), ((32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G011082E0AtanShifted : QI := ⟨((32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Rat) / (5005 * 2 ^ 468)), ((32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Rat) / (5005 * 2 ^ 468))⟩
def q11EdgeS000G011082E0AtanPositive : QI := ⟨((113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113 : Rat) / (95462799072265625 * 2 ^ 468)), ((113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191 : Rat) / (95462799072265625 * 2 ^ 468))⟩
def q11EdgeS000G011082E0AtanValue : QI := ⟨((1717879746115 : Rat) / 1099511627776), ((1717879746117 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0eb31c053a5fe566 : q11EdgeS000G011082E0AtanSeries.lo = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f484a2dc18847cd2 : q11EdgeS000G011082E0AtanSeries.hi = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanSeries_exact : atser q11EdgeS000G011082E0AtanRatio = q11EdgeS000G011082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082E0AtanRatio q11EdgeS000G011082E0AtanDown q11EdgeS000G011082E0AtanUp q11EdgeS000G011082E0AtanH0 q11EdgeS000G011082E0AtanP6 q11EdgeS000G011082E0AtanSeries
    q11EdgeS000G011082E0AtanDown_exact q11EdgeS000G011082E0AtanUp_exact q11EdgeS000G011082E0AtanH0_exact q11EdgeS000G011082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E0AtanDown = N3.frac (576831051) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G011082E0AtanUp = N3.frac (9229296817) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082E0AtanH0 = N3.frac (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437) (((385 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_a134d04a65dd7282
  have hBridge7 : q11EdgeS000G011082E0AtanP6 = N3.frac (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_160ef92f3a93c6b5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (576831051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576831051 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (576831051 : Int) * (904167659130179979943109705077169677118330495312258000981999270147070436156783380496977875064653539668533396437 : Int) * (((385 * 2 ^ 396 : Nat) : Int) : Int) = (521551981096271463649742891387963820957497230976320355889605671080167564259345758151404649997290794237870310695354365287 : Int) * 68719476736 * ((385 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanH0) = N3.frac (521551981096271463649742891387963820957497230976320355889605671080167564259345758151404649997290794237870310695354365287) (((385 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (576831051 : Int) * (1357011620336853291995295002900566796583021686943414376350949721590877666036522232518524280000510303987601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (782766439178120058454455903578181993768687608435362692239027872753423356112274123768526737401712639185497375798651 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanP6) = N3.frac (782766439178120058454455903578181993768687608435362692239027872753423356112274123768526737401712639185497375798651) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (782766439178120058454455903578181993768687608435362692239027872753423356112274123768526737401712639185497375798651 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (782766439178120058454455903578181993768687608435362692239027872753423356112274123768526737401712639185497375798651 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanP6) / (13 : Rat)) = N3.frac (782766439178120058454455903578181993768687608435362692239027872753423356112274123768526737401712639185497375798651) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((521551981096271463649742891387963820957497230976320355889605671080167564259345758151404649997290794237870310695354365287 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (782766439178120058454455903578181993768687608435362692239027872753423356112274123768526737401712639185497375798651 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanH0) - ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanP6) / (13 : Rat))) = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((521551981096271463649742891387963820957497230976320355889605671080167564259345758151404649997290794237870310695354365287 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (782766439178120058454455903578181993768687608435362692239027872753423356112274123768526737401712639185497375798651 : Int) * ((385 * 2 ^ 396 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (32018474729842837069166663079681403153109620713726250590070569099897851420991454349467147014393391390937551526150074073735376218366463954300411 : Int) * ((385 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanH0) + ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanP6) / (13 : Rat))) = N3.frac (32018474729842837069166663079681403153109620713726250590070569099897851420991454349467147014393391390937551526150074073735376218366463954300411) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9229296817 : Int) * 68719476736 - (576831051 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G011082E0AtanUp - q11EdgeS000G011082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((32018474729842837069166663079681403153109620713726250590070569099897851420991454349467147014393391390937551526150074073735376218366463954300411 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 468 : Nat) : Int)) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanH0) + ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G011082E0AtanUp - q11EdgeS000G011082E0AtanDown)) = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082E0AtanSeries.lo = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0eb31c053a5fe566
  have hBridge52 : q11EdgeS000G011082E0AtanSeries.hi = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f484a2dc18847cd2
  have hInt53 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanH0) - ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanP6) / (13 : Rat))) = q11EdgeS000G011082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanH0) + ((q11EdgeS000G011082E0AtanDown * q11EdgeS000G011082E0AtanP6) / (13 : Rat))) + (q11EdgeS000G011082E0AtanUp - q11EdgeS000G011082E0AtanDown)) = q11EdgeS000G011082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a92fade06e034f2c : q11EdgeS000G011082E0AtanShifted.lo = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b7e99dafdfa5793 : q11EdgeS000G011082E0AtanShifted.hi = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanShifted_exact : atanS q11EdgeS000G011082E0AtanReduced = q11EdgeS000G011082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082E0AtanReduced q11EdgeS000G011082E0AtanRatio q11EdgeS000G011082E0AtanIndex q11EdgeS000G011082E0AtanSeries q11EdgeS000G011082E0AtanShifted
    q11EdgeS000G011082E0AtanIndex_exact q11EdgeS000G011082E0AtanRatio_exact q11EdgeS000G011082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E0AtanSeries.lo = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0eb31c053a5fe566
  have hBridge5 : q11EdgeS000G011082E0AtanSeries.hi = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f484a2dc18847cd2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082E0AtanSeries.lo) = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) + (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * 1) * (((5005 * 2 ^ 468 : Nat) : Int) : Int) = (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * 1 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082E0AtanSeries.hi) = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082E0AtanShifted.lo = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a92fade06e034f2c
  have hBridge17 : q11EdgeS000G011082E0AtanShifted.hi = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b7e99dafdfa5793
  have hInt18 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082E0AtanSeries.lo) = q11EdgeS000G011082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) = (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082E0AtanSeries.hi) = q11EdgeS000G011082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_548841752e434701 : q11EdgeS000G011082E0AtanPositive.lo = N3.frac (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a014469b1b83654 : q11EdgeS000G011082E0AtanPositive.hi = N3.frac (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082E0AtanPositive_exact : atanP q11EdgeS000G011082E0AtanMagnitude = q11EdgeS000G011082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082E0AtanMagnitude q11EdgeS000G011082E0AtanReduced q11EdgeS000G011082E0AtanShifted q11EdgeS000G011082E0AtanPositive
    q11EdgeS000G011082E0AtanReduced_exact q11EdgeS000G011082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E0AtanMagnitude = N3.frac (3007985392430067913769) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (1 : Int) * 25249019025000000000 < (3007985392430067913769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2982736373405067913768 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082E0AtanShifted.lo = N3.frac (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a92fade06e034f2c
  have hBridge24 : q11EdgeS000G011082E0AtanShifted.hi = N3.frac (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691) (((5005 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5b7e99dafdfa5793
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (32018474733312140023935332672728893901018654197651092480634559589579913996235499260858936075222159366575356173244434826450832437617467869277691 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113 : Int) * 100000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082E0AtanShifted.hi) = N3.frac (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 468 : Nat) : Int) - (32018474729842837069166662476951244985957175703795204834870433898008392925762181325415684994257407184486476224384486274416644045533484589339141 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) = (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191 : Int) * 200000000000000000000 * ((5005 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082E0AtanShifted.lo) = N3.frac (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082E0AtanPositive.lo = N3.frac (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_548841752e434701
  have hBridge46 : q11EdgeS000G011082E0AtanPositive.hi = N3.frac (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a014469b1b83654
  have hInt47 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082E0AtanShifted.hi) = q11EdgeS000G011082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) = (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082E0AtanShifted.lo) = q11EdgeS000G011082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082E0AtanValue_exact : atanI q11EdgeS000G011082E0AtanArgument = q11EdgeS000G011082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082E0AtanArgument q11EdgeS000G011082E0AtanMagnitude q11EdgeS000G011082E0AtanPositive q11EdgeS000G011082E0AtanValue
    q11EdgeS000G011082E0AtanMagnitude_exact q11EdgeS000G011082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E0AtanArgument = N3.frac (3007985392430067913769) (25249019025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25249019025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25249019024999999999 rfl
  have hInt7 : (0 : Int) * 25249019025000000000 ≤ (3007985392430067913769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007985392430067913769 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082E0AtanPositive.lo = N3.frac (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_548841752e434701
  have hBridge10 : q11EdgeS000G011082E0AtanPositive.hi = N3.frac (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191) (((95462799072265625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_4a014469b1b83654
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1717879746115 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) ≤ (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39630918598465816868913474293465376689221217713725933495005893323165656696755141167058333470567320230586368894768243707794580202877774844936424389566621810688 rfl
  have hInt13 : (113675027449339126558702296381328685023269488038432300214940781078080340887223215466509503608935662861759484376608123709435048209725254199042436744083658072113 : Int) * 1099511627776 < ((1717879746115 : Int)+1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 33125637703524432875073838876123877199578282491074604339171275614816336043395990957893390705880412682045959518019000703352233420146552220663575610433378189311 rfl
  have hBridge14 : (rdn q11EdgeS000G011082E0AtanPositive.lo) = N3.frac (1717879746115) 1099511627776 := root129_rdn_cert (1717879746115 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1717879746117 : Int)-1) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) < (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39630918998449227763968493521527510122829154812777055707512133562318323428990488103079458350614755316388528020703326875728451393098306103172273809290969481215 rfl
  have hInt17 : (113675027449405298261541983059089888425673305953726655474210296723551127044077384505463696773491001350564344009698537051885824834243184853164869840213916426191 : Int) * 1099511627776 ≤ (1717879746117 : Int) * ((95462799072265625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 33125637303541021980018819648061743765970345392023482126665035375663669311160644021872265825832977596243800392083917535418362229926020962427726190709030518784 rfl
  have hBridge18 : (rup q11EdgeS000G011082E0AtanPositive.hi) = N3.frac (1717879746117) 1099511627776 := root129_rup_cert (1717879746117 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082E0AtanValue.lo = N3.frac (1717879746115) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G011082E0AtanValue.hi = N3.frac (1717879746117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1717879746115 : Int) * 1099511627776 = (1717879746115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082E0AtanPositive.lo) = q11EdgeS000G011082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1717879746117 : Int) * 1099511627776 = (1717879746117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082E0AtanPositive.hi) = q11EdgeS000G011082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082E0 : EV := ⟨⟨((-35981042163 : Rat) / 137438953472), ((-143924168525 : Rat) / 549755813888)⟩, ⟨((965464037161 : Rat) / 1099511627776), ((482732018633 : Rat) / 549755813888)⟩, ⟨((1717879746115 : Rat) / 1099511627776), ((1717879746117 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G011082E0AtU_exact : edge q11EdgeS000G011082E0U q11EdgeS000G011082Y = q11EdgeS000G011082E0 := by
  refine q11Edge082_exact q11EdgeS000G011082E0U q11EdgeS000G011082Y q11EdgeS000G011082E0LogArgument q11EdgeS000G011082E0AtanArgument q11EdgeS000G011082E0LogValue q11EdgeS000G011082E0AtanValue q11EdgeS000G011082E0
    q11EdgeS000G011082E0LogArgument_exact q11EdgeS000G011082E0AtanArgument_exact q11EdgeS000G011082E0LogValue_exact q11EdgeS000G011082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082E0U = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (3007985392430067913769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3007985392430067913769 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082E0LogValue.lo = N3.frac (965464037161) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G011082E0LogValue.hi = N3.frac (482732018633) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (965464037161 : Int) * (1099511627776 : Int) = (965464037161 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.lo) = N3.frac (965464037161) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (482732018633 : Int) * (549755813888 : Int) = (482732018633 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.hi) = N3.frac (482732018633) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082E0AtanValue.lo = N3.frac (1717879746115) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G011082E0AtanValue.hi = N3.frac (1717879746117) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((965464037161 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-134047590615 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.lo) - (1 : Rat)) = N3.frac (-134047590615) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (274899293352780133003486560256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3007985392430067913769 : Int) * (-134047590615 : Int) * (274899293352780133003486560256000 : Int) = (-80642638892073172744310806735587 : Int) * 1250097254127377405000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.lo) - (1 : Rat))) = N3.frac (-80642638892073172744310806735587) (274899293352780133003486560256000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (1717879746115 : Int) * (4295301458637189578179477504 : Int) = (135546182475999390118359375 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.lo) = N3.frac (135546182475999390118359375) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (274899293352780133003486560256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (274899293352780133003486560256000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-80642638892073172744310806735587 : Int) * 4295301458637189578179477504 + (135546182475999390118359375 : Int) * 274899293352780133003486560256000) * (274899293352780133003486560256000 : Int) = (-71967683213609211776735806735587 : Int) * 274899293352780133003486560256000 * 4295301458637189578179477504 := rfl
  have hBridge57 : ((q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.lo)) = N3.frac (-71967683213609211776735806735587) (274899293352780133003486560256000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((482732018633 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67023795255 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.hi) - (1 : Rat)) = N3.frac (-67023795255) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137449646676390066501743280128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3007985392430067913769 : Int) * (-67023795255 : Int) * (137449646676390066501743280128000 : Int) = (-40321319414452739751639690273219 : Int) * 1250097254127377405000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.hi) - (1 : Rat))) = N3.frac (-40321319414452739751639690273219) (137449646676390066501743280128000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (1717879746117 : Int) * (4295301458637189578179477504 : Int) = (135546182476157196487265625 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.hi) = N3.frac (135546182476157196487265625) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137449646676390066501743280128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137449646676390066501743280128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-40321319414452739751639690273219 : Int) * 4295301458637189578179477504 + (135546182476157196487265625 : Int) * 137449646676390066501743280128000) * (137449646676390066501743280128000 : Int) = (-35983841575215709464047190273219 : Int) * 137449646676390066501743280128000 * 4295301458637189578179477504 := rfl
  have hBridge77 : ((q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.hi)) = N3.frac (-35983841575215709464047190273219) (137449646676390066501743280128000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (274899293352780133003486560256000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-287848337304 : Int) * 274899293352780133003486560256000 ≤ (-71967683213609211776735806735587 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179325634350486052850001392959488 rfl
  have hInt80 : (-71967683213609211776735806735587 : Int) * 1099511627776 < ((-287848337304 : Int)+1) * 274899293352780133003486560256000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95573659002294080153485167296511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.lo))) = N3.frac (-287848337304) 1099511627776 := root129_rdn_cert (-287848337304 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137449646676390066501743280128000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-287848337050 : Int)-1) * 137449646676390066501743280128000 < (-35983841575215709464047190273219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47261135200889451172637553197055 rfl
  have hInt84 : (-35983841575215709464047190273219 : Int) * 1099511627776 ≤ (-287848337050 : Int) * 137449646676390066501743280128000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90188511475500615329105726930944 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.hi))) = N3.frac (-287848337050) 1099511627776 := root129_rup_cert (-287848337050 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082E0.g.lo = N3.frac (-35981042163) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-287848337304 : Int) * 137438953472 = (-35981042163 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.lo))) = q11EdgeS000G011082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082E0.g.hi = N3.frac (-143924168525) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-287848337050 : Int) * 549755813888 = (-143924168525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082E0AtanValue.hi))) = q11EdgeS000G011082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082E0.l.lo = N3.frac (965464037161) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (965464037161 : Int) * 1099511627776 = (965464037161 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.lo) = q11EdgeS000G011082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082E0.l.hi = N3.frac (482732018633) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (482732018633 : Int) * 549755813888 = (482732018633 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082E0LogValue.hi) = q11EdgeS000G011082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082E0.a.lo = N3.frac (1717879746115) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1717879746115 : Int) * 1099511627776 = (1717879746115 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G011082E0AtanValue.lo = q11EdgeS000G011082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082E0.a.hi = N3.frac (1717879746117) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1717879746117 : Int) * 1099511627776 = (1717879746117 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G011082E0AtanValue.hi = q11EdgeS000G011082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082E0_exact : edge (q11EdgeS000G011082X) q11EdgeS000G011082Y = q11EdgeS000G011082E0 := by
  rw [q11EdgeS000G011082E0U_exact]
  exact q11EdgeS000G011082E0AtU_exact

end Li2Lean.P0.Q11Data
end
