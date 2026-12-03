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
def q11EdgeS000G011082P00U : Rat := ((2695461078898223562519 : Rat) / 1250097254127377405000)
def q11EdgeS000G011082P00LogArgument : Rat := ((7266147940816900200982358839228323901625361 : Rat) / 1562743144776808804440516743304534025000000)
def q11EdgeS000G011082P00AtanArgument : Rat := ((898487026299407854173 : Rat) / 8416339675000000000)
theorem q11EdgeS000G011082P00U_exact : q11EdgeS000G011082X - pinnedEdge 0 = q11EdgeS000G011082P00U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (8 : Int) * 1250097254127377405000) * (1250097254127377405000 : Int) = (2695461078898223562519 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 0) = N3.frac (2695461078898223562519) (1250097254127377405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P00U = N3.frac (2695461078898223562519) (1250097254127377405000) := rfl
  have hInt9 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2695461078898223562519 : Int) * 1250097254127377405000 = (2695461078898223562519 : Int) * 1250097254127377405000 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 0) = q11EdgeS000G011082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P00LogArgument_exact : q11EdgeS000G011082P00U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P00LogArgument := by
  have hBridge1 : q11EdgeS000G011082P00U = N3.frac (2695461078898223562519) (1250097254127377405000) := rfl
  have hInt2 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2695461078898223562519 : Int) * (2695461078898223562519 : Int) * (1562743144776808804440516743304534025000000 : Int) = (7265510427855175389031733839228323901625361 : Int) * 1250097254127377405000 * 1250097254127377405000 := rfl
  have hBridge6 : (q11EdgeS000G011082P00U * q11EdgeS000G011082P00U) = N3.frac (7265510427855175389031733839228323901625361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00U ^ 2) = (q11EdgeS000G011082P00U * q11EdgeS000G011082P00U) := pow_two q11EdgeS000G011082P00U
  have hBridge8 : (q11EdgeS000G011082P00U ^ 2) = N3.frac (7265510427855175389031733839228323901625361) (1562743144776808804440516743304534025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((7265510427855175389031733839228323901625361 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 1562743144776808804440516743304534025000000) * (1562743144776808804440516743304534025000000 : Int) = (7266147940816900200982358839228323901625361 : Int) * 1562743144776808804440516743304534025000000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P00U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (7266147940816900200982358839228323901625361) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P00LogArgument = N3.frac (7266147940816900200982358839228323901625361) (1562743144776808804440516743304534025000000) := rfl
  have hInt23 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7266147940816900200982358839228323901625361 : Int) * 1562743144776808804440516743304534025000000 = (7266147940816900200982358839228323901625361 : Int) * 1562743144776808804440516743304534025000000 := rfl
  have hBridge26 : ((q11EdgeS000G011082P00U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P00AtanArgument_exact : q11EdgeS000G011082P00U / q11EdgeS000G011082Y = q11EdgeS000G011082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P00U = N3.frac (2695461078898223562519) (1250097254127377405000) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2695461078898223562519 : Int) * 250019450825475481 * (8416339675000000000 : Int) = (898487026299407854173 : Int) * 1250097254127377405000 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P00U / q11EdgeS000G011082Y) = N3.frac (898487026299407854173) (8416339675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P00AtanArgument = N3.frac (898487026299407854173) (8416339675000000000) := rfl
  have hInt10 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (898487026299407854173 : Int) * 8416339675000000000 = (898487026299407854173 : Int) * 8416339675000000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P00U / q11EdgeS000G011082Y) = q11EdgeS000G011082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P00LogK : Int := 2
def q11EdgeS000G011082P00LogDown : Rat := ((1278075379305 : Rat) / 1099511627776)
def q11EdgeS000G011082P00LogUp : Rat := ((639037689653 : Rat) / 549755813888)
def q11EdgeS000G011082P00LogY : Rat := ((178563751529 : Rat) / 2377587007081)
theorem q11EdgeS000G011082P00LogK_exact : logRed q11EdgeS000G011082P00LogArgument = q11EdgeS000G011082P00LogK := by
  have hBridge1 : q11EdgeS000G011082P00LogArgument = N3.frac (7266147940816900200982358839228323901625361) (1562743144776808804440516743304534025000000) := rfl
  have hInt2 : (1562743144776808804440516743304534025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-606195634708141018852184547262367023591759 : Int) * 7266147940816900200982358839228323901625361 + (2818573978448539985253168220801520684224249 : Int) * 1562743144776808804440516743304534025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P00LogArgument.num = (7266147940816900200982358839228323901625361 : Int) ∧ q11EdgeS000G011082P00LogArgument.den = (1562743144776808804440516743304534025000000 : Nat) := N3.canonical hInt2 (-606195634708141018852184547262367023591759) (2818573978448539985253168220801520684224249) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7266147940816900200982358839228323901625361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7266147940816900200982358839228323901625361 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7266147940816900200982358839228323901625361 = 142 := N3.log2 hInt5 hInt6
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
  have hInt21 : (7266147940816900200982358839228323901625361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (7266147940816900200982358839228323901625361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P00LogArgument / pow2z (2 : Int)) = N3.frac (7266147940816900200982358839228323901625361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (7266147940816900200982358839228323901625361 : Int) * 3 ≤ (4 : Int) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3205446493978240268101191375187572695123917 rfl
  have hBridge42 : (q11EdgeS000G011082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6250972579107235217762066973218136100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6250972579107235217762066973218136099999999 rfl
  have hInt45 : (2 : Int) * 6250972579107235217762066973218136100000000 ≤ (7266147940816900200982358839228323901625361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9296498664236230167422942571248699504876083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7266147940816900200982358839228323901625361 : Int) - (Nat.log2 1562743144776808804440516743304534025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G011082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G011082P00LogDown_exact : rdn (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK) = q11EdgeS000G011082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogArgument = N3.frac (7266147940816900200982358839228323901625361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250972579107235217762066973218136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266147940816900200982358839228323901625361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (7266147940816900200982358839228323901625361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK) = N3.frac (7266147940816900200982358839228323901625361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250972579107235217762066973218136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278075379305 : Int) * 6250972579107235217762066973218136100000000 ≤ (7266147940816900200982358839228323901625361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1186681941546901543493724287654554733627136 rfl
  have hInt18 : (7266147940816900200982358839228323901625361 : Int) * 1099511627776 < ((1278075379305 : Int)+1) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5064290637560333674268342685563581366372863 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK)) = N3.frac (1278075379305) 1099511627776 := root129_rdn_cert (1278075379305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P00LogDown = N3.frac (1278075379305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278075379305 : Int) * 1099511627776 = (1278075379305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK)) = q11EdgeS000G011082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P00LogUp_exact : rup (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK) = q11EdgeS000G011082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogArgument = N3.frac (7266147940816900200982358839228323901625361) (1562743144776808804440516743304534025000000) := rfl
  have hInt10 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6250972579107235217762066973218136100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7266147940816900200982358839228323901625361 : Int) * 1 * (6250972579107235217762066973218136100000000 : Int) = (7266147940816900200982358839228323901625361 : Int) * 1562743144776808804440516743304534025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK) = N3.frac (7266147940816900200982358839228323901625361) (6250972579107235217762066973218136100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6250972579107235217762066973218136100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278075379306 : Int)-1) * 6250972579107235217762066973218136100000000 < (7266147940816900200982358839228323901625361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1186681941546901543493724287654554733627135 rfl
  have hInt18 : (7266147940816900200982358839228323901625361 : Int) * 1099511627776 ≤ (1278075379306 : Int) * 6250972579107235217762066973218136100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5064290637560333674268342685563581366372864 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK)) = N3.frac (1278075379306) 1099511627776 := root129_rup_cert (1278075379306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P00LogUp = N3.frac (639037689653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278075379306 : Int) * 549755813888 = (639037689653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P00LogArgument / pow2z q11EdgeS000G011082P00LogK)) = q11EdgeS000G011082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P00LogY_exact : logCoordinate q11EdgeS000G011082P00LogDown = q11EdgeS000G011082P00LogY := by
  have hBridge1 : q11EdgeS000G011082P00LogDown = N3.frac (1278075379305) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278075379305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178563751529 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P00LogDown - (1 : Rat)) = N3.frac (178563751529) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278075379305 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377587007081 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P00LogDown + (1 : Rat)) = N3.frac (2377587007081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178563751529 : Int) * 1099511627776 * (2377587007081 : Int) = (178563751529 : Int) * 1099511627776 * (2377587007081 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P00LogDown - (1 : Rat)) / (q11EdgeS000G011082P00LogDown + (1 : Rat))) = N3.frac (178563751529) (2377587007081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P00LogDown = ((q11EdgeS000G011082P00LogDown - (1 : Rat)) / (q11EdgeS000G011082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P00LogDown = N3.frac (178563751529) (2377587007081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt23 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178563751529 : Int) * 2377587007081 = (178563751529 : Int) * 2377587007081 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P00LogDown = q11EdgeS000G011082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P00LogH0 : Rat := ((20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788 : Rat) / 20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465)
def q11EdgeS000G011082P00LogH1 : Rat := ((1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803 : Rat) / 3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065)
def q11EdgeS000G011082P00LogH2 : Rat := ((125691421662587157405293712813693721011132812268495157398924139613958591768928 : Rat) / 625924212500753567099489863952301564378295381412513805089262730743522726436665)
def q11EdgeS000G011082P00LogH3 : Rat := ((3177537714757220304135365993505293711410612112375759 : Rat) / 22145164450639890073880921002936860907545720498541653)
def q11EdgeS000G011082P00LogH4 : Rat := ((62469084858885252634086740 : Rat) / 559639077647798327269915539)
def q11EdgeS000G011082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P00LogP1 : Rat := ((31885013360110449837841 : Rat) / 5652919976240387144140561)
def q11EdgeS000G011082P00LogP2 : Rat := ((1016654076974421878710352436278199103195541281 : Rat) / 31955504257777619154229323236561126850715325394721)
def q11EdgeS000G011082P00LogP3 : Rat := ((32416028826940199258898103429447208078924738813627973319400671414321 : Rat) / 180641908369625849090761865498499729979306026381677865826627050719631378481)
def q11EdgeS000G011082P00LogP4 : Rat := ((1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961 : Rat) / 1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841)
def q11EdgeS000G011082P00LogP5 : Rat := ((32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201 : Rat) / 5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801)
def q11EdgeS000G011082P00LogP6 : Rat := ((1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041 : Rat) / 32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361)
theorem q11EdgeS000G011082P00LogH6_exact : hsum (q11EdgeS000G011082P00LogY ^ 2) 6 0 = q11EdgeS000G011082P00LogH6 := by
  have hBridge1 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt2 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge6 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge8 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P00LogH5_exact : hsum (q11EdgeS000G011082P00LogY ^ 2) 5 1 = q11EdgeS000G011082P00LogH5 := by
  have hBridge1 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt2 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge6 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge8 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31885013360110449837841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5652919976240387144140561 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH6)) = q11EdgeS000G011082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 5 0 q11EdgeS000G011082P00LogH6 q11EdgeS000G011082P00LogH5 q11EdgeS000G011082P00LogH6_exact hBridge32
theorem q11EdgeS000G011082P00LogH4_exact : hsum (q11EdgeS000G011082P00LogY ^ 2) 4 2 = q11EdgeS000G011082P00LogH4 := by
  have hBridge1 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt2 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge6 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge8 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogH4 = N3.frac (62469084858885252634086740) (559639077647798327269915539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62182119738644258585546171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31885013360110449837841 : Int) * (1 : Int) * (62182119738644258585546171 : Int) = (31885013360110449837841 : Int) * 5652919976240387144140561 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH5) = N3.frac (31885013360110449837841) (62182119738644258585546171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62182119738644258585546171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559639077647798327269915539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62182119738644258585546171 + (31885013360110449837841 : Int) * 9) * (559639077647798327269915539 : Int) = (62469084858885252634086740 : Int) * 9 * 62182119738644258585546171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH5)) = N3.frac (62469084858885252634086740) (559639077647798327269915539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559639077647798327269915539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559639077647798327269915539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62469084858885252634086740 : Int) * 559639077647798327269915539 = (62469084858885252634086740 : Int) * 559639077647798327269915539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH5)) = q11EdgeS000G011082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 4 1 q11EdgeS000G011082P00LogH5 q11EdgeS000G011082P00LogH4 q11EdgeS000G011082P00LogH5_exact hBridge32
theorem q11EdgeS000G011082P00LogH3_exact : hsum (q11EdgeS000G011082P00LogY ^ 2) 3 3 = q11EdgeS000G011082P00LogH3 := by
  have hBridge1 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt2 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge6 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge8 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogH3 = N3.frac (3177537714757220304135365993505293711410612112375759) (22145164450639890073880921002936860907545720498541653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P00LogH4 = N3.frac (62469084858885252634086740) (559639077647798327269915539) := rfl
  have hInt19 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559639077647798327269915539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3163594921519984296268703000419551558220817214077379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31885013360110449837841 : Int) * (62469084858885252634086740 : Int) * (3163594921519984296268703000419551558220817214077379 : Int) = (1991827605319429695237570440820307598542128328340 : Int) * 5652919976240387144140561 * 559639077647798327269915539 := rfl
  have hBridge23 : ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH4) = N3.frac (1991827605319429695237570440820307598542128328340) (3163594921519984296268703000419551558220817214077379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3163594921519984296268703000419551558220817214077379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22145164450639890073880921002936860907545720498541653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3163594921519984296268703000419551558220817214077379 + (1991827605319429695237570440820307598542128328340 : Int) * 7) * (22145164450639890073880921002936860907545720498541653 : Int) = (3177537714757220304135365993505293711410612112375759 : Int) * 7 * 3163594921519984296268703000419551558220817214077379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH4)) = N3.frac (3177537714757220304135365993505293711410612112375759) (22145164450639890073880921002936860907545720498541653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22145164450639890073880921002936860907545720498541653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22145164450639890073880921002936860907545720498541653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3177537714757220304135365993505293711410612112375759 : Int) * 22145164450639890073880921002936860907545720498541653 = (3177537714757220304135365993505293711410612112375759 : Int) * 22145164450639890073880921002936860907545720498541653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH4)) = q11EdgeS000G011082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 3 2 q11EdgeS000G011082P00LogH4 q11EdgeS000G011082P00LogH3 q11EdgeS000G011082P00LogH4_exact hBridge32
theorem q11EdgeS000G011082P00LogH2_exact : hsum (q11EdgeS000G011082P00LogY ^ 2) 2 4 = q11EdgeS000G011082P00LogH2 := by
  have hBridge1 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt2 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge6 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge8 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogH2 = N3.frac (125691421662587157405293712813693721011132812268495157398924139613958591768928) (625924212500753567099489863952301564378295381412513805089262730743522726436665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P00LogH3 = N3.frac (3177537714757220304135365993505293711410612112375759) (22145164450639890073880921002936860907545720498541653) := rfl
  have hInt19 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22145164450639890073880921002936860907545720498541653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125184842500150713419897972790460312875659076282502761017852546148704545287333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31885013360110449837841 : Int) * (3177537714757220304135365993505293711410612112375759 : Int) * (125184842500150713419897972790460312875659076282502761017852546148704545287333 : Int) = (101315832487288797079148004646681627094747197198479276214318693050809296319 : Int) * 5652919976240387144140561 * 22145164450639890073880921002936860907545720498541653 := rfl
  have hBridge23 : ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH3) = N3.frac (101315832487288797079148004646681627094747197198479276214318693050809296319) (125184842500150713419897972790460312875659076282502761017852546148704545287333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125184842500150713419897972790460312875659076282502761017852546148704545287333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625924212500753567099489863952301564378295381412513805089262730743522726436665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125184842500150713419897972790460312875659076282502761017852546148704545287333 + (101315832487288797079148004646681627094747197198479276214318693050809296319 : Int) * 5) * (625924212500753567099489863952301564378295381412513805089262730743522726436665 : Int) = (125691421662587157405293712813693721011132812268495157398924139613958591768928 : Int) * 5 * 125184842500150713419897972790460312875659076282502761017852546148704545287333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH3)) = N3.frac (125691421662587157405293712813693721011132812268495157398924139613958591768928) (625924212500753567099489863952301564378295381412513805089262730743522726436665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625924212500753567099489863952301564378295381412513805089262730743522726436665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625924212500753567099489863952301564378295381412513805089262730743522726436665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125691421662587157405293712813693721011132812268495157398924139613958591768928 : Int) * 625924212500753567099489863952301564378295381412513805089262730743522726436665 = (125691421662587157405293712813693721011132812268495157398924139613958591768928 : Int) * 625924212500753567099489863952301564378295381412513805089262730743522726436665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH3)) = q11EdgeS000G011082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 2 3 q11EdgeS000G011082P00LogH3 q11EdgeS000G011082P00LogH2 q11EdgeS000G011082P00LogH3_exact hBridge32
theorem q11EdgeS000G011082P00LogH1_exact : hsum (q11EdgeS000G011082P00LogY ^ 2) 1 5 = q11EdgeS000G011082P00LogH1 := by
  have hBridge1 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt2 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge6 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge8 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogH1 = N3.frac (1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803) (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P00LogH2 = N3.frac (125691421662587157405293712813693721011132812268495157398924139613958591768928) (625924212500753567099489863952301564378295381412513805089262730743522726436665) := rfl
  have hInt19 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625924212500753567099489863952301564378295381412513805089262730743522726436665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31885013360110449837841 : Int) * (125691421662587157405293712813693721011132812268495157398924139613958591768928 : Int) * (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) = (4007672658962867523172850473940571318283331723245259514430768626705379883607277483679046814942404448 : Int) * 5652919976240387144140561 * 625924212500753567099489863952301564378295381412513805089262730743522726436665 := rfl
  have hBridge23 : ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH2) = N3.frac (4007672658962867523172850473940571318283331723245259514430768626705379883607277483679046814942404448) (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 + (4007672658962867523172850473940571318283331723245259514430768626705379883607277483679046814942404448 : Int) * 3) * (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) = (1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803 : Int) * 3 * 3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH2)) = N3.frac (1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803) (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803 : Int) * 3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 = (1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803 : Int) * 3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH2)) = q11EdgeS000G011082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 1 4 q11EdgeS000G011082P00LogH2 q11EdgeS000G011082P00LogH1 q11EdgeS000G011082P00LogH2_exact hBridge32
theorem q11EdgeS000G011082P00LogH0_exact : hsum (q11EdgeS000G011082P00LogY ^ 2) 0 6 = q11EdgeS000G011082P00LogH0 := by
  have hBridge1 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt2 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge6 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge8 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P00LogH0 = N3.frac (20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788) (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P00LogH1 = N3.frac (1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803) (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065) := rfl
  have hInt19 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31885013360110449837841 : Int) * (1183440834144977163656988987947828897600826565879901395408292838728396659466952331058106878210083760803 : Int) * (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) = (37734026807612851888323730841699965935261587405231601236225059830251168464507338529950931730500258452569449815791718781946323 : Int) * 5652919976240387144140561 * 3538299484458042888401448412421664978847629702469968407681586210305073838750035160723283494185424069065 := rfl
  have hBridge23 : ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH1) = N3.frac (37734026807612851888323730841699965935261587405231601236225059830251168464507338529950931730500258452569449815791718781946323) (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 + (37734026807612851888323730841699965935261587405231601236225059830251168464507338529950931730500258452569449815791718781946323 : Int) * 1) * (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) = (20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788 : Int) * 1 * 20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH1)) = N3.frac (20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788) (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788 : Int) * 20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 = (20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788 : Int) * 20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P00LogY ^ 2) * q11EdgeS000G011082P00LogH1)) = q11EdgeS000G011082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 0 5 q11EdgeS000G011082P00LogH1 q11EdgeS000G011082P00LogH0 q11EdgeS000G011082P00LogH1_exact hBridge32
theorem q11EdgeS000G011082P00LogP0_exact : (q11EdgeS000G011082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P00LogP0 := by
  have hBridge1 : q11EdgeS000G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P00LogP1_exact : (q11EdgeS000G011082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P00LogP1 := by
  have hBridge1 : q11EdgeS000G011082P00LogP1 = N3.frac (31885013360110449837841) (5652919976240387144140561) := rfl
  have hBridge2 : q11EdgeS000G011082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt4 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge8 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge10 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31885013360110449837841 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 1 * 5652919976240387144140561 := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogP0 * (q11EdgeS000G011082P00LogY ^ 2)) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31885013360110449837841 : Int) * 5652919976240387144140561 = (31885013360110449837841 : Int) * 5652919976240387144140561 := rfl
  have hBridge19 : (q11EdgeS000G011082P00LogP0 * (q11EdgeS000G011082P00LogY ^ 2)) = q11EdgeS000G011082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 0 q11EdgeS000G011082P00LogP0 q11EdgeS000G011082P00LogP1 q11EdgeS000G011082P00LogP0_exact hBridge19
theorem q11EdgeS000G011082P00LogP2_exact : (q11EdgeS000G011082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P00LogP2 := by
  have hBridge1 : q11EdgeS000G011082P00LogP2 = N3.frac (1016654076974421878710352436278199103195541281) (31955504257777619154229323236561126850715325394721) := rfl
  have hBridge2 : q11EdgeS000G011082P00LogP1 = N3.frac (31885013360110449837841) (5652919976240387144140561) := rfl
  have hBridge3 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt4 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge8 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge10 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge9.trans hBridge8
  have hInt11 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31955504257777619154229323236561126850715325394721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31885013360110449837841 : Int) * (31885013360110449837841 : Int) * (31955504257777619154229323236561126850715325394721 : Int) = (1016654076974421878710352436278199103195541281 : Int) * 5652919976240387144140561 * 5652919976240387144140561 := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogP1 * (q11EdgeS000G011082P00LogY ^ 2)) = N3.frac (1016654076974421878710352436278199103195541281) (31955504257777619154229323236561126850715325394721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31955504257777619154229323236561126850715325394721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31955504257777619154229323236561126850715325394721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1016654076974421878710352436278199103195541281 : Int) * 31955504257777619154229323236561126850715325394721 = (1016654076974421878710352436278199103195541281 : Int) * 31955504257777619154229323236561126850715325394721 := rfl
  have hBridge19 : (q11EdgeS000G011082P00LogP1 * (q11EdgeS000G011082P00LogY ^ 2)) = q11EdgeS000G011082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 1 q11EdgeS000G011082P00LogP1 q11EdgeS000G011082P00LogP2 q11EdgeS000G011082P00LogP1_exact hBridge19
theorem q11EdgeS000G011082P00LogP3_exact : (q11EdgeS000G011082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P00LogP3 := by
  have hBridge1 : q11EdgeS000G011082P00LogP3 = N3.frac (32416028826940199258898103429447208078924738813627973319400671414321) (180641908369625849090761865498499729979306026381677865826627050719631378481) := rfl
  have hBridge2 : q11EdgeS000G011082P00LogP2 = N3.frac (1016654076974421878710352436278199103195541281) (31955504257777619154229323236561126850715325394721) := rfl
  have hBridge3 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt4 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge8 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge10 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge9.trans hBridge8
  have hInt11 : (31955504257777619154229323236561126850715325394721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180641908369625849090761865498499729979306026381677865826627050719631378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1016654076974421878710352436278199103195541281 : Int) * (31885013360110449837841 : Int) * (180641908369625849090761865498499729979306026381677865826627050719631378481 : Int) = (32416028826940199258898103429447208078924738813627973319400671414321 : Int) * 31955504257777619154229323236561126850715325394721 * 5652919976240387144140561 := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogP2 * (q11EdgeS000G011082P00LogY ^ 2)) = N3.frac (32416028826940199258898103429447208078924738813627973319400671414321) (180641908369625849090761865498499729979306026381677865826627050719631378481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180641908369625849090761865498499729979306026381677865826627050719631378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180641908369625849090761865498499729979306026381677865826627050719631378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32416028826940199258898103429447208078924738813627973319400671414321 : Int) * 180641908369625849090761865498499729979306026381677865826627050719631378481 = (32416028826940199258898103429447208078924738813627973319400671414321 : Int) * 180641908369625849090761865498499729979306026381677865826627050719631378481 := rfl
  have hBridge19 : (q11EdgeS000G011082P00LogP2 * (q11EdgeS000G011082P00LogY ^ 2)) = q11EdgeS000G011082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 2 q11EdgeS000G011082P00LogP2 q11EdgeS000G011082P00LogP3 q11EdgeS000G011082P00LogP2_exact hBridge19
theorem q11EdgeS000G011082P00LogP4_exact : (q11EdgeS000G011082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P00LogP4 := by
  have hBridge1 : q11EdgeS000G011082P00LogP4 = N3.frac (1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961) (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841) := rfl
  have hBridge2 : q11EdgeS000G011082P00LogP3 = N3.frac (32416028826940199258898103429447208078924738813627973319400671414321) (180641908369625849090761865498499729979306026381677865826627050719631378481) := rfl
  have hBridge3 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt4 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge8 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge10 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge9.trans hBridge8
  have hInt11 : (180641908369625849090761865498499729979306026381677865826627050719631378481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32416028826940199258898103429447208078924738813627973319400671414321 : Int) * (31885013360110449837841 : Int) * (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 : Int) = (1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961 : Int) * 180641908369625849090761865498499729979306026381677865826627050719631378481 * 5652919976240387144140561 := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogP3 * (q11EdgeS000G011082P00LogY ^ 2)) = N3.frac (1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961) (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961 : Int) * 1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 = (1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961 : Int) * 1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 := rfl
  have hBridge19 : (q11EdgeS000G011082P00LogP3 * (q11EdgeS000G011082P00LogY ^ 2)) = q11EdgeS000G011082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 3 q11EdgeS000G011082P00LogP3 q11EdgeS000G011082P00LogP4 q11EdgeS000G011082P00LogP3_exact hBridge19
theorem q11EdgeS000G011082P00LogP5_exact : (q11EdgeS000G011082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P00LogP5 := by
  have hBridge1 : q11EdgeS000G011082P00LogP5 = N3.frac (32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201) (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801) := rfl
  have hBridge2 : q11EdgeS000G011082P00LogP4 = N3.frac (1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961) (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841) := rfl
  have hBridge3 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt4 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge8 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge10 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge9.trans hBridge8
  have hInt11 : (1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1033585512228713726418412853186935570911340121623625901890422443612624458985578278575120961 : Int) * (31885013360110449837841 : Int) * (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 : Int) = (32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201 : Int) * 1021154252368843546436204448029340542235968168101000983457889238183282493145753293138032754454667841 * 5652919976240387144140561 := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogP4 * (q11EdgeS000G011082P00LogY ^ 2)) = N3.frac (32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201) (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201 : Int) * 5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 = (32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201 : Int) * 5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 := rfl
  have hBridge19 : (q11EdgeS000G011082P00LogP4 * (q11EdgeS000G011082P00LogY ^ 2)) = q11EdgeS000G011082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 4 q11EdgeS000G011082P00LogP4 q11EdgeS000G011082P00LogP5 q11EdgeS000G011082P00LogP4_exact hBridge19
theorem q11EdgeS000G011082P00LogP6_exact : (q11EdgeS000G011082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P00LogP6 := by
  have hBridge1 : q11EdgeS000G011082P00LogP6 = N3.frac (1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041) (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361) := rfl
  have hBridge2 : q11EdgeS000G011082P00LogP5 = N3.frac (32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201) (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801) := rfl
  have hBridge3 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hInt4 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge8 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge10 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge9.trans hBridge8
  have hInt11 : (5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32955887866229139894686947127448083793318394327340209046439495569130622073665936797408921081327272994679410085201 : Int) * (31885013360110449837841 : Int) * (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 : Int) = (1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041 : Int) * 5772503272038653358121839731462960568504865097729242342946689080952777592225751266628556663384201545092277717765538670398801 * 5652919976240387144140561 := rfl
  have hBridge15 : (q11EdgeS000G011082P00LogP5 * (q11EdgeS000G011082P00LogY ^ 2)) = N3.frac (1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041) (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041 : Int) * 32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 = (1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041 : Int) * 32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 := rfl
  have hBridge19 : (q11EdgeS000G011082P00LogP5 * (q11EdgeS000G011082P00LogY ^ 2)) = q11EdgeS000G011082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00LogY ^ 2) 5 q11EdgeS000G011082P00LogP5 q11EdgeS000G011082P00LogP6 q11EdgeS000G011082P00LogP5_exact hBridge19
def q11EdgeS000G011082P00LogPositive : QI := ⟨((1689711427799 : Rat) / 1099511627776), ((211213928475 : Rat) / 137438953472)⟩
theorem q11EdgeS000G011082P00LogPositive_exact : logPos q11EdgeS000G011082P00LogArgument q11EdgeS000G011082P00LogK = q11EdgeS000G011082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P00LogArgument q11EdgeS000G011082P00LogK q11EdgeS000G011082P00LogDown q11EdgeS000G011082P00LogUp q11EdgeS000G011082P00LogY q11EdgeS000G011082P00LogH0 q11EdgeS000G011082P00LogP6 q11EdgeS000G011082P00LogPositive
    q11EdgeS000G011082P00LogDown_exact q11EdgeS000G011082P00LogUp_exact q11EdgeS000G011082P00LogY_exact q11EdgeS000G011082P00LogH0_exact q11EdgeS000G011082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P00LogDown = N3.frac (1278075379305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P00LogUp = N3.frac (639037689653) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G011082P00LogY = N3.frac (178563751529) (2377587007081) := rfl
  have hBridge7 : q11EdgeS000G011082P00LogH0 = N3.frac (20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788) (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465) := rfl
  have hBridge8 : q11EdgeS000G011082P00LogP6 = N3.frac (1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041) (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278075379305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278075379304 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377587007081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377587007080 rfl
  have hInt15 : (0 : Int) * 2377587007081 ≤ (178563751529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178563751529 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G011082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178563751529 : Int) * (20039457864421546737780498400360858335804619151037056319546502725331625525526735477397899770356758612197311741873383211713791788 : Int) * (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 : Int) = (3578320774878434040998897433303818271811784458376255847315080938607037714465830040632587770060430404514231642597632984795061519094872643852 : Int) * 2377587007081 * 20001723837613933885892174669519158369869357563631824718310277665501374357062228138867948838626258353744742292057591492931845465 := rfl
  have hBridge21 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0) = N3.frac (3578320774878434040998897433303818271811784458376255847315080938607037714465830040632587770060430404514231642597632984795061519094872643852) (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3578320774878434040998897433303818271811784458376255847315080938607037714465830040632587770060430404514231642597632984795061519094872643852 : Int) * (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 : Int) = (7156641549756868081997794866607636543623568916752511694630161877214075428931660081265175540120860809028463285195265969590123038189745287704 : Int) * 1 * 47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) = N3.frac (7156641549756868081997794866607636543623568916752511694630161877214075428931660081265175540120860809028463285195265969590123038189745287704) (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77584228185253580956834760166982322611173459862360859313421154423557751157243379442142238809353783556897471410743623571748660339499948091248702744930732837783241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178563751529 : Int) * (1050798924909017990834133490177812851584042463476108975523653397015408971927977614175682919936984916170119563158865702585051990443891041 : Int) * (77584228185253580956834760166982322611173459862360859313421154423557751157243379442142238809353783556897471410743623571748660339499948091248702744930732837783241 : Int) = (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689 : Int) * 2377587007081 * 32631499059420301388373845430643388913544540311480492351206407203885780729171284204902018455872525746003875611403570244706073610234342994464269867361 := rfl
  have hBridge31 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) = N3.frac (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689) (77584228185253580956834760166982322611173459862360859313421154423557751157243379442142238809353783556897471410743623571748660339499948091248702744930732837783241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377587007081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178563751529 : Int) * (178563751529 : Int) * (5652919976240387144140561 : Int) = (31885013360110449837841 : Int) * 2377587007081 * 2377587007081 := rfl
  have hBridge36 : (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) = N3.frac (31885013360110449837841) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G011082P00LogY ^ 2) = (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogY) := pow_two q11EdgeS000G011082P00LogY
  have hBridge38 : (q11EdgeS000G011082P00LogY ^ 2) = N3.frac (31885013360110449837841) (5652919976240387144140561) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5652919976240387144140561 - (31885013360110449837841 : Int) * 1) * (5652919976240387144140561 : Int) = (5621034962880276694302720 : Int) * 1 * 5652919976240387144140561 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2)) = N3.frac (5621034962880276694302720) (5652919976240387144140561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77584228185253580956834760166982322611173459862360859313421154423557751157243379442142238809353783556897471410743623571748660339499948091248702744930732837783241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5652919976240387144140561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77146618213306673577190146879948476126562012728619483457302810246604256360227602656838666292217455753716479474028125746711448836278023070917660064086210453176320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5621034962880276694302720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689 : Int) * 5652919976240387144140561 * (77146618213306673577190146879948476126562012728619483457302810246604256360227602656838666292217455753716479474028125746711448836278023070917660064086210453176320 : Int) = (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689 : Int) * 77584228185253580956834760166982322611173459862360859313421154423557751157243379442142238809353783556897471410743623571748660339499948091248702744930732837783241 * (5621034962880276694302720 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))) = N3.frac (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689) (77146618213306673577190146879948476126562012728619483457302810246604256360227602656838666292217455753716479474028125746711448836278023070917660064086210453176320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77146618213306673577190146879948476126562012728619483457302810246604256360227602656838666292217455753716479474028125746711448836278023070917660064086210453176320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689 : Int) * (38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 : Int) = (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689 : Int) * 1 * 77146618213306673577190146879948476126562012728619483457302810246604256360227602656838666292217455753716479474028125746711448836278023070917660064086210453176320 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2)))) = N3.frac (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689) (38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G011082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G011082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G011082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G011082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639037689653 : Int) * 1099511627776 - (1278075379305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G011082P00LogUp - q11EdgeS000G011082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278075379305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278075379305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278075379305 : Int) = (1 : Int) * 1099511627776 * (1278075379305 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G011082P00LogUp - q11EdgeS000G011082P00LogDown) / q11EdgeS000G011082P00LogDown) = N3.frac (1) (1278075379305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7156641549756868081997794866607636543623568916752511694630161877214075428931660081265175540120860809028463285195265969590123038189745287704 : Int) * 38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 - (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689 : Int) * 47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665) * (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 : Int) = (1340924412266124751549862908971209487461790911710715107018736850040269510907983697740088906320545040280735842649699321444565391396619205341148135764136214237618337 : Int) * 47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 * 38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) = N3.frac (1340924412266124751549862908971209487461790911710715107018736850040269510907983697740088906320545040280735842649699321444565391396619205341148135764136214237618337) (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G011082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1340924412266124751549862908971209487461790911710715107018736850040269510907983697740088906320545040280735842649699321444565391396619205341148135764136214237618337 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960) * (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 : Int) = (1305905283084551185625272383713309810771102824473473659422661708323003564783663426541688803807755501572440829273307590514776267870899779672233459515982159306474060750155933537489 : Int) * 8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) + ((q11EdgeS000G011082P00LogK : Rat) * L2.lo)) = N3.frac (1305905283084551185625272383713309810771102824473473659422661708323003564783663426541688803807755501572440829273307590514776267870899779672233459515982159306474060750155933537489) (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1782086880727384159633092392926809798523582494031110067863694916696558321921257621372973191350223227910850675850049704749034468118022332938197947480391461468372992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7156641549756868081997794866607636543623568916752511694630161877214075428931660081265175540120860809028463285195265969590123038189745287704 : Int) * 38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 + (187634598134394217446697011992128536058915912509532980733132387846976277847664730781140873069516974908422123970121717669877236611169842261073151689 : Int) * 47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665) * (1782086880727384159633092392926809798523582494031110067863694916696558321921257621372973191350223227910850675850049704749034468118022332938197947480391461468372992 : Int) = (268184882453242287746840199819933972296266255018874865234063250855473643614233800156090905485233185472818791898421402493167917526036537724892499246252166006739731 : Int) * 47555838715533206720100983741980536026007736658687620144610128974241492302899743636364267326706835446817435994812852954965153025043352737665 * 38573309106653336788595073439974238063281006364309741728651405123302128180113801328419333146108727876858239737014062873355724418139011535458830032043105226588160 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) = N3.frac (268184882453242287746840199819933972296266255018874865234063250855473643614233800156090905485233185472818791898421402493167917526036537724892499246252166006739731) (1782086880727384159633092392926809798523582494031110067863694916696558321921257621372973191350223227910850675850049704749034468118022332938197947480391461468372992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1782086880727384159633092392926809798523582494031110067863694916696558321921257621372973191350223227910850675850049704749034468118022332938197947480391461468372992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278075379305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((268184882453242287746840199819933972296266255018874865234063250855473643614233800156090905485233185472818791898421402493167917526036537724892499246252166006739731 : Int) * 1278075379305 + (1 : Int) * 1782086880727384159633092392926809798523582494031110067863694916696558321921257621372973191350223227910850675850049704749034468118022332938197947480391461468372992) * (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 : Int) = (1340924412273183198419050177384549772768430465861316296410898010618314864927351076030705283688906190430076498777397147843086970809516057560985475866135308707749727 : Int) * 1782086880727384159633092392926809798523582494031110067863694916696558321921257621372973191350223227910850675850049704749034468118022332938197947480391461468372992 * 1278075379305 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) + ((q11EdgeS000G011082P00LogUp - q11EdgeS000G011082P00LogDown) / q11EdgeS000G011082P00LogDown)) = N3.frac (1340924412273183198419050177384549772768430465861316296410898010618314864927351076030705283688906190430076498777397147843086970809516057560985475866135308707749727) (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G011082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1340924412273183198419050177384549772768430465861316296410898010618314864927351076030705283688906190430076498777397147843086970809516057560985475866135308707749727 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960) * (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 : Int) = (1305905283085224331576258114573124848203103030284008068695561048525178367058177083869110179138449101880198243904311929606804893947731344505619659923313560921570474312435054422831 : Int) * 8910434403636920798165461964634048992617912470155550339318474583482791609606288106864865956751116139554253379250248523745172340590111664690989737401957307341864960 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) + ((q11EdgeS000G011082P00LogUp - q11EdgeS000G011082P00LogDown) / q11EdgeS000G011082P00LogDown)) + ((q11EdgeS000G011082P00LogK : Rat) * L2.hi)) = N3.frac (1305905283085224331576258114573124848203103030284008068695561048525178367058177083869110179138449101880198243904311929606804893947731344505619659923313560921570474312435054422831) (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689711427799 : Int) * 849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 ≤ (1305905283084551185625272383713309810771102824473473659422661708323003564783663426541688803807755501572440829273307590514776267870899779672233459515982159306474060750155933537489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3749897338783973028955936637810389754336161900834251139438622598236803536495257904743877084270120384377647444025758532412500778023286684678803914506345020662129629400309694464 rfl
  have hInt114 : (1305905283084551185625272383713309810771102824473473659422661708323003564783663426541688803807755501572440829273307590514776267870899779672233459515982159306474060750155933537489 : Int) * 1099511627776 < ((1689711427799 : Int)+1) * 849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 846015346538333260072456070182300788893459750856614931305942025393209845023674735196840171830745685771232759360082720370897544520563717470574581381548238275337870370599690305535 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) + ((q11EdgeS000G011082P00LogK : Rat) * L2.lo))) = N3.frac (1689711427799) 1099511627776 := root129_rdn_cert (1689711427799 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689711427800 : Int)-1) * 849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 < (1305905283085224331576258114573124848203103030284008068695561048525178367058177083869110179138449101880198243904311929606804893947731344505619659923313560921570474312435054422831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 743881697637928422453223809778727592062037950004976399829052406739695370352641448412314646572559641453316920239490282258327191311762726605382438008759436061861086730060988153855 rfl
  have hInt118 : (1305905283085224331576258114573124848203103030284008068695561048525178367058177083869110179138449101880198243904311929606804893947731344505619659923313560921570474312435054422831 : Int) * 1099511627776 ≤ (1689711427800 : Int) * 849765243877117233101412006820111178647795912757449182445380647991446648560169993101584048915015806155610406804108478903310045298587004155253385296054583296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105883546239188810648188197041383586585757962752472782616328241251751278207528544689269402342456164702293486564618196644982853986824277549870947287295147234138913269939011846144 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) + ((q11EdgeS000G011082P00LogUp - q11EdgeS000G011082P00LogDown) / q11EdgeS000G011082P00LogDown)) + ((q11EdgeS000G011082P00LogK : Rat) * L2.hi))) = N3.frac (1689711427800) 1099511627776 := root129_rup_cert (1689711427800 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G011082P00LogPositive.lo = N3.frac (1689711427799) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G011082P00LogPositive.hi = N3.frac (211213928475) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689711427799 : Int) * 1099511627776 = (1689711427799 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) + ((q11EdgeS000G011082P00LogK : Rat) * L2.lo))) = q11EdgeS000G011082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689711427800 : Int) * 137438953472 = (211213928475 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P00LogY * q11EdgeS000G011082P00LogP6) / ((1 : Rat) - (q11EdgeS000G011082P00LogY ^ 2))))) + ((q11EdgeS000G011082P00LogUp - q11EdgeS000G011082P00LogDown) / q11EdgeS000G011082P00LogDown)) + ((q11EdgeS000G011082P00LogK : Rat) * L2.hi))) = q11EdgeS000G011082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G011082P00LogValue : QI := ⟨((1689711427799 : Rat) / 1099511627776), ((211213928475 : Rat) / 137438953472)⟩
theorem q11EdgeS000G011082P00LogValue_exact : logI q11EdgeS000G011082P00LogArgument = q11EdgeS000G011082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P00LogArgument q11EdgeS000G011082P00LogK q11EdgeS000G011082P00LogPositive q11EdgeS000G011082P00LogValue q11EdgeS000G011082P00LogK_exact q11EdgeS000G011082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P00LogArgument = N3.frac (7266147940816900200982358839228323901625361) (1562743144776808804440516743304534025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt7 : (0 : Int) * 1562743144776808804440516743304534025000000 < (7266147940816900200982358839228323901625361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7266147940816900200982358839228323901625360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P00LogPositive.lo = N3.frac (1689711427799) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082P00LogPositive.hi = N3.frac (211213928475) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G011082P00LogValue.lo = N3.frac (1689711427799) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082P00LogValue.hi = N3.frac (211213928475) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1689711427799 : Int) * 1099511627776 = (1689711427799 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082P00LogPositive.lo = q11EdgeS000G011082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (211213928475 : Int) * 137438953472 = (211213928475 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G011082P00LogPositive.hi = q11EdgeS000G011082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P00AtanMagnitude : Rat := ((898487026299407854173 : Rat) / 8416339675000000000)
def q11EdgeS000G011082P00AtanReduced : Rat := ((8416339675000000000 : Rat) / 898487026299407854173)
def q11EdgeS000G011082P00AtanRatio : Rat := ((8416339675000000000 : Rat) / 898487026299407854173)
def q11EdgeS000G011082P00AtanDown : Rat := ((5149692241 : Rat) / 549755813888)
def q11EdgeS000G011082P00AtanUp : Rat := ((10299384483 : Rat) / 1099511627776)
def q11EdgeS000G011082P00AtanIndex : Nat := 0
theorem q11EdgeS000G011082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P00AtanArgument = q11EdgeS000G011082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P00AtanArgument = N3.frac (898487026299407854173) (8416339675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (0 : Int) * 8416339675000000000 ≤ (898487026299407854173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898487026299407854173 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P00AtanMagnitude = N3.frac (898487026299407854173) (8416339675000000000) := rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (898487026299407854173 : Int) * 8416339675000000000 = (898487026299407854173 : Int) * 8416339675000000000 := rfl
  have hBridge11 : q11EdgeS000G011082P00AtanArgument = q11EdgeS000G011082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P00AtanMagnitude = q11EdgeS000G011082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P00AtanMagnitude = N3.frac (898487026299407854173) (8416339675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt5 : (1 : Int) * 8416339675000000000 < (898487026299407854173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890070686624407854172 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8416339675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8416339675000000000 * (898487026299407854173 : Int) = (8416339675000000000 : Int) * 1 * (898487026299407854173 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P00AtanMagnitude) = N3.frac (8416339675000000000) (898487026299407854173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P00AtanReduced = N3.frac (8416339675000000000) (898487026299407854173) := rfl
  have hInt14 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8416339675000000000 : Int) * 898487026299407854173 = (8416339675000000000 : Int) * 898487026299407854173 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P00AtanMagnitude) = q11EdgeS000G011082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P00AtanIndex_exact : atIdx q11EdgeS000G011082P00AtanReduced = q11EdgeS000G011082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P00AtanReduced = N3.frac (8416339675000000000) (898487026299407854173) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (898487026299407854173 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 898487026299407854172 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8416339675000000000 : Int) * 8 < (1 : Int) * 898487026299407854173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 831156308899407854172 rfl
  have hBridge13 : q11EdgeS000G011082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P00AtanIndex]
theorem q11EdgeS000G011082P00AtanRatio_exact : (q11EdgeS000G011082P00AtanReduced - (q11EdgeS000G011082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P00AtanReduced * ((q11EdgeS000G011082P00AtanIndex : Rat) / 4)) = q11EdgeS000G011082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P00AtanReduced = N3.frac (8416339675000000000) (898487026299407854173) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8416339675000000000 : Int) * 1 - (0 : Int) * 898487026299407854173) * (898487026299407854173 : Int) = (8416339675000000000 : Int) * 898487026299407854173 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P00AtanReduced - ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (8416339675000000000) (898487026299407854173) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8416339675000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 898487026299407854173 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P00AtanReduced * ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P00AtanReduced * ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8416339675000000000 : Int) * 1 * (898487026299407854173 : Int) = (8416339675000000000 : Int) * 898487026299407854173 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P00AtanReduced - ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P00AtanReduced * ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8416339675000000000) (898487026299407854173) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P00AtanRatio = N3.frac (8416339675000000000) (898487026299407854173) := rfl
  have hInt35 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (898487026299407854173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8416339675000000000 : Int) * 898487026299407854173 = (8416339675000000000 : Int) * 898487026299407854173 := rfl
  have hBridge38 : ((q11EdgeS000G011082P00AtanReduced - ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P00AtanReduced * ((q11EdgeS000G011082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P00AtanDown_exact : rdn q11EdgeS000G011082P00AtanRatio = q11EdgeS000G011082P00AtanDown := by
  have hBridge1 : q11EdgeS000G011082P00AtanRatio = N3.frac (8416339675000000000) (898487026299407854173) := rfl
  have hInt2 : 0 < (898487026299407854173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10299384482 : Int) * 898487026299407854173 ≤ (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28533673741684856614 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 < ((10299384482 : Int)+1) * 898487026299407854173 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869953352557722997558 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P00AtanRatio) = N3.frac (10299384482) 1099511627776 := root129_rdn_cert (10299384482 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10299384482 : Int) * 549755813888 = (5149692241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P00AtanRatio) = q11EdgeS000G011082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P00AtanUp_exact : rup q11EdgeS000G011082P00AtanRatio = q11EdgeS000G011082P00AtanUp := by
  have hBridge1 : q11EdgeS000G011082P00AtanRatio = N3.frac (8416339675000000000) (898487026299407854173) := rfl
  have hInt2 : 0 < (898487026299407854173 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10299384483 : Int)-1) * 898487026299407854173 < (8416339675000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28533673741684856613 rfl
  have hInt4 : (8416339675000000000 : Int) * 1099511627776 ≤ (10299384483 : Int) * 898487026299407854173 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 869953352557722997559 rfl
  have hBridge5 : (rup q11EdgeS000G011082P00AtanRatio) = N3.frac (10299384483) 1099511627776 := root129_rup_cert (10299384483 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P00AtanUp = N3.frac (10299384483) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10299384483 : Int) * 1099511627776 = (10299384483 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P00AtanRatio) = q11EdgeS000G011082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P00AtanH0 : Rat := ((8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G011082P00AtanH1 : Rat := ((9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G011082P00AtanH2 : Rat := ((19130441878129072581814268747443308312684746643143872157167522698187956517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G011082P00AtanH3 : Rat := ((9042424272159108626304199178777504954146267854079 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G011082P00AtanH4 : Rat := ((3324307329968637090023255 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G011082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P00AtanP1 : Rat := ((26519330177015602081 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G011082P00AtanP2 : Rat := ((703274873037570364803974840098931530561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G011082P00AtanP3 : Rat := ((18650378563282055981641345555459215768440310617050266697441 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G011082P00AtanP4 : Rat := ((494595547046010716073569683443046510607058638246610311325257618219142076974721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G011082P00AtanP5 : Rat := ((13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G011082P00AtanP6 : Rat := ((347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G011082P00AtanH6_exact : hsum (-q11EdgeS000G011082P00AtanDown ^ 2) 6 0 = q11EdgeS000G011082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge8 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (-26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P00AtanH5_exact : hsum (-q11EdgeS000G011082P00AtanDown ^ 2) 5 1 = q11EdgeS000G011082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge8 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (-26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-26519330177015602081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH6)) = q11EdgeS000G011082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P00AtanDown ^ 2) 5 0 q11EdgeS000G011082P00AtanH6 q11EdgeS000G011082P00AtanH5 q11EdgeS000G011082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b5d81ebaf180c5d : q11EdgeS000G011082P00AtanH4 = N3.frac (3324307329968637090023255) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanH4_exact : hsum (-q11EdgeS000G011082P00AtanDown ^ 2) 4 2 = q11EdgeS000G011082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge8 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (-26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P00AtanH4 = N3.frac (3324307329968637090023255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b5d81ebaf180c5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-26519330177015602081 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-26519330177015602081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH5) = N3.frac (-26519330177015602081) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-26519330177015602081 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324307329968637090023255 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH5)) = N3.frac (3324307329968637090023255) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324307329968637090023255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324307329968637090023255 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH5)) = q11EdgeS000G011082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P00AtanDown ^ 2) 4 1 q11EdgeS000G011082P00AtanH5 q11EdgeS000G011082P00AtanH4 q11EdgeS000G011082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5718ac019ab897ee : q11EdgeS000G011082P00AtanH3 = N3.frac (9042424272159108626304199178777504954146267854079) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanH3_exact : hsum (-q11EdgeS000G011082P00AtanDown ^ 2) 3 3 = q11EdgeS000G011082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge8 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (-26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P00AtanH3 = N3.frac (9042424272159108626304199178777504954146267854079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5718ac019ab897ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P00AtanH4 = N3.frac (3324307329968637090023255) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_4b5d81ebaf180c5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-26519330177015602081 : Int) * (3324307329968637090023255 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-88158403693311440157246236356604282116393655 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH4) = N3.frac (-88158403693311440157246236356604282116393655) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-88158403693311440157246236356604282116393655 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042424272159108626304199178777504954146267854079 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH4)) = N3.frac (9042424272159108626304199178777504954146267854079) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042424272159108626304199178777504954146267854079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042424272159108626304199178777504954146267854079 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH4)) = q11EdgeS000G011082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P00AtanDown ^ 2) 3 2 q11EdgeS000G011082P00AtanH4 q11EdgeS000G011082P00AtanH3 q11EdgeS000G011082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_fb0bc6065e676c12 : q11EdgeS000G011082P00AtanH2 = N3.frac (19130441878129072581814268747443308312684746643143872157167522698187956517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanH2_exact : hsum (-q11EdgeS000G011082P00AtanDown ^ 2) 2 4 = q11EdgeS000G011082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge8 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (-26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P00AtanH2 = N3.frac (19130441878129072581814268747443308312684746643143872157167522698187956517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb0bc6065e676c12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P00AtanH3 = N3.frac (9042424272159108626304199178777504954146267854079) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5718ac019ab897ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-26519330177015602081 : Int) * (9042424272159108626304199178777504954146267854079 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-239799034874047390974900557721248301945485542487874748598890036738399 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH3) = N3.frac (-239799034874047390974900557721248301945485542487874748598890036738399) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-239799034874047390974900557721248301945485542487874748598890036738399 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130441878129072581814268747443308312684746643143872157167522698187956517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH3)) = N3.frac (19130441878129072581814268747443308312684746643143872157167522698187956517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130441878129072581814268747443308312684746643143872157167522698187956517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130441878129072581814268747443308312684746643143872157167522698187956517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH3)) = q11EdgeS000G011082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P00AtanDown ^ 2) 2 3 q11EdgeS000G011082P00AtanH3 q11EdgeS000G011082P00AtanH2 q11EdgeS000G011082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d7ef4a5712c58dd0 : q11EdgeS000G011082P00AtanH1 = N3.frac (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanH1_exact : hsum (-q11EdgeS000G011082P00AtanDown ^ 2) 1 5 = q11EdgeS000G011082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge8 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (-26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P00AtanH1 = N3.frac (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7ef4a5712c58dd0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P00AtanH2 = N3.frac (19130441878129072581814268747443308312684746643143872157167522698187956517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_fb0bc6065e676c12
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26519330177015602081 : Int) * (19130441878129072581814268747443308312684746643143872157167522698187956517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-507326504598311345523678800522137663081248932580327219794793580322438110898948380559802711877 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH2) = N3.frac (-507326504598311345523678800522137663081248932580327219794793580322438110898948380559802711877) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-507326504598311345523678800522137663081248932580327219794793580322438110898948380559802711877 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH2)) = N3.frac (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH2)) = q11EdgeS000G011082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P00AtanDown ^ 2) 1 4 q11EdgeS000G011082P00AtanH2 q11EdgeS000G011082P00AtanH1 q11EdgeS000G011082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9c8f1fd693a682a5 : q11EdgeS000G011082P00AtanH0 = N3.frac (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanH0_exact : hsum (-q11EdgeS000G011082P00AtanDown ^ 2) 0 6 = q11EdgeS000G011082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge8 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (-26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P00AtanH0 = N3.frac (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c8f1fd693a682a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P00AtanH1 = N3.frac (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d7ef4a5712c58dd0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-26519330177015602081 : Int) * (9636465433216695224460140659581636816892089545293724162189709335461332965313475408168351175459003 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-255552608562871232760480343696752325729102799754823800052416527031928484506100866545879138657393110760909487576985243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH1) = N3.frac (-255552608562871232760480343696752325729102799754823800052416527031928484506100866545879138657393110760909487576985243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-255552608562871232760480343696752325729102799754823800052416527031928484506100866545879138657393110760909487576985243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH1)) = N3.frac (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P00AtanDown ^ 2)) * q11EdgeS000G011082P00AtanH1)) = q11EdgeS000G011082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P00AtanDown ^ 2) 0 5 q11EdgeS000G011082P00AtanH1 q11EdgeS000G011082P00AtanH0 q11EdgeS000G011082P00AtanH1_exact hBridge33
theorem q11EdgeS000G011082P00AtanP0_exact : (q11EdgeS000G011082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2f5434519fcd0416 : q11EdgeS000G011082P00AtanP1 = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanP1_exact : (q11EdgeS000G011082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P00AtanP1 = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f5434519fcd0416
  have hBridge2 : q11EdgeS000G011082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge10 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (26519330177015602081 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00AtanP0 * (q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26519330177015602081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (26519330177015602081 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P00AtanP0 * (q11EdgeS000G011082P00AtanDown ^ 2)) = q11EdgeS000G011082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00AtanDown ^ 2) 0 q11EdgeS000G011082P00AtanP0 q11EdgeS000G011082P00AtanP1 q11EdgeS000G011082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f6027adc6a1194b3 : q11EdgeS000G011082P00AtanP2 = N3.frac (703274873037570364803974840098931530561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanP2_exact : (q11EdgeS000G011082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P00AtanP2 = N3.frac (703274873037570364803974840098931530561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6027adc6a1194b3
  have hBridge2 : q11EdgeS000G011082P00AtanP1 = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2f5434519fcd0416
  have hBridge3 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge10 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26519330177015602081 : Int) * (26519330177015602081 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (703274873037570364803974840098931530561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00AtanP1 * (q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (703274873037570364803974840098931530561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (703274873037570364803974840098931530561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (703274873037570364803974840098931530561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P00AtanP1 * (q11EdgeS000G011082P00AtanDown ^ 2)) = q11EdgeS000G011082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00AtanDown ^ 2) 1 q11EdgeS000G011082P00AtanP1 q11EdgeS000G011082P00AtanP2 q11EdgeS000G011082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cce8704db6bb15c9 : q11EdgeS000G011082P00AtanP3 = N3.frac (18650378563282055981641345555459215768440310617050266697441) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanP3_exact : (q11EdgeS000G011082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P00AtanP3 = N3.frac (18650378563282055981641345555459215768440310617050266697441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cce8704db6bb15c9
  have hBridge2 : q11EdgeS000G011082P00AtanP2 = N3.frac (703274873037570364803974840098931530561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f6027adc6a1194b3
  have hBridge3 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge10 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (703274873037570364803974840098931530561 : Int) * (26519330177015602081 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18650378563282055981641345555459215768440310617050266697441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00AtanP2 * (q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (18650378563282055981641345555459215768440310617050266697441) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18650378563282055981641345555459215768440310617050266697441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18650378563282055981641345555459215768440310617050266697441 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P00AtanP2 * (q11EdgeS000G011082P00AtanDown ^ 2)) = q11EdgeS000G011082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00AtanDown ^ 2) 2 q11EdgeS000G011082P00AtanP2 q11EdgeS000G011082P00AtanP3 q11EdgeS000G011082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb411a5cb10cc568 : q11EdgeS000G011082P00AtanP4 = N3.frac (494595547046010716073569683443046510607058638246610311325257618219142076974721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanP4_exact : (q11EdgeS000G011082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P00AtanP4 = N3.frac (494595547046010716073569683443046510607058638246610311325257618219142076974721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb411a5cb10cc568
  have hBridge2 : q11EdgeS000G011082P00AtanP3 = N3.frac (18650378563282055981641345555459215768440310617050266697441) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cce8704db6bb15c9
  have hBridge3 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge10 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18650378563282055981641345555459215768440310617050266697441 : Int) * (26519330177015602081 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (494595547046010716073569683443046510607058638246610311325257618219142076974721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00AtanP3 * (q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (494595547046010716073569683443046510607058638246610311325257618219142076974721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (494595547046010716073569683443046510607058638246610311325257618219142076974721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (494595547046010716073569683443046510607058638246610311325257618219142076974721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P00AtanP3 * (q11EdgeS000G011082P00AtanDown ^ 2)) = q11EdgeS000G011082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00AtanDown ^ 2) 3 q11EdgeS000G011082P00AtanP3 q11EdgeS000G011082P00AtanP4 q11EdgeS000G011082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_05a1ccf60dd5c398 : q11EdgeS000G011082P00AtanP5 = N3.frac (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanP5_exact : (q11EdgeS000G011082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P00AtanP5 = N3.frac (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_05a1ccf60dd5c398
  have hBridge2 : q11EdgeS000G011082P00AtanP4 = N3.frac (494595547046010716073569683443046510607058638246610311325257618219142076974721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cb411a5cb10cc568
  have hBridge3 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge10 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (494595547046010716073569683443046510607058638246610311325257618219142076974721 : Int) * (26519330177015602081 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00AtanP4 * (q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P00AtanP4 * (q11EdgeS000G011082P00AtanDown ^ 2)) = q11EdgeS000G011082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00AtanDown ^ 2) 4 q11EdgeS000G011082P00AtanP4 q11EdgeS000G011082P00AtanP5 q11EdgeS000G011082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_188743c19c2b2838 : q11EdgeS000G011082P00AtanP6 = N3.frac (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanP6_exact : (q11EdgeS000G011082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P00AtanP6 = N3.frac (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_188743c19c2b2838
  have hBridge2 : q11EdgeS000G011082P00AtanP5 = N3.frac (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_05a1ccf60dd5c398
  have hBridge3 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5149692241 : Int) * (5149692241 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (26519330177015602081 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P00AtanDown ^ 2) = (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanDown) := pow_two q11EdgeS000G011082P00AtanDown
  have hBridge10 : (q11EdgeS000G011082P00AtanDown ^ 2) = N3.frac (26519330177015602081) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13116342616194811910022446628162568425716543505007117885132942529190771367671497611891084831994401 : Int) * (26519330177015602081 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P00AtanP5 * (q11EdgeS000G011082P00AtanDown ^ 2)) = N3.frac (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P00AtanP5 * (q11EdgeS000G011082P00AtanDown ^ 2)) = q11EdgeS000G011082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P00AtanDown ^ 2) 5 q11EdgeS000G011082P00AtanP5 q11EdgeS000G011082P00AtanP6 q11EdgeS000G011082P00AtanP5_exact hBridge19
def q11EdgeS000G011082P00AtanSeries : QI := ⟨((176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Rat) / (45045 * 2 ^ 507)), ((176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G011082P00AtanShifted : QI := ⟨((176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Rat) / (45045 * 2 ^ 507)), ((176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G011082P00AtanPositive : QI := ⟨((562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971 : Rat) / (859165191650390625 * 2 ^ 507)), ((562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G011082P00AtanValue : QI := ⟨((214601217865 : Rat) / 137438953472), ((858404871461 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_2fdc737952d92ba2 : q11EdgeS000G011082P00AtanSeries.lo = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_008e3ad67e2f5375 : q11EdgeS000G011082P00AtanSeries.hi = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanSeries_exact : atser q11EdgeS000G011082P00AtanRatio = q11EdgeS000G011082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P00AtanRatio q11EdgeS000G011082P00AtanDown q11EdgeS000G011082P00AtanUp q11EdgeS000G011082P00AtanH0 q11EdgeS000G011082P00AtanP6 q11EdgeS000G011082P00AtanSeries
    q11EdgeS000G011082P00AtanDown_exact q11EdgeS000G011082P00AtanUp_exact q11EdgeS000G011082P00AtanH0_exact q11EdgeS000G011082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P00AtanDown = N3.frac (5149692241) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G011082P00AtanUp = N3.frac (10299384483) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G011082P00AtanH0 = N3.frac (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_9c8f1fd693a682a5
  have hBridge7 : q11EdgeS000G011082P00AtanP6 = N3.frac (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_188743c19c2b2838
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (5149692241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5149692241 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5149692241 : Int) * (8737533341503876838882239452264151045088753877818662629284161128798499331562715324320681805544621499394516913642862530917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (44995607654221317828611475620028788519345597000961428947021303949167433660192201510546013689843008114713729948129916220492897514997 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanH0) = N3.frac (44995607654221317828611475620028788519345597000961428947021303949167433660192201510546013689843008114713729948129916220492897514997) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5149692241 : Int) * (347836620553730846636218900980803433838042884294214683925807607429995919385707088121137571509508124803065625035948481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1791251546001208864524897423958390733181926291875178119000998855641023936722237277996125420096096648024806702261439238681435921 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanP6) = N3.frac (1791251546001208864524897423958390733181926291875178119000998855641023936722237277996125420096096648024806702261439238681435921) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1791251546001208864524897423958390733181926291875178119000998855641023936722237277996125420096096648024806702261439238681435921 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1791251546001208864524897423958390733181926291875178119000998855641023936722237277996125420096096648024806702261439238681435921 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanP6) / (13 : Rat)) = N3.frac (1791251546001208864524897423958390733181926291875178119000998855641023936722237277996125420096096648024806702261439238681435921) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((44995607654221317828611475620028788519345597000961428947021303949167433660192201510546013689843008114713729948129916220492897514997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1791251546001208864524897423958390733181926291875178119000998855641023936722237277996125420096096648024806702261439238681435921 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanH0) - ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanP6) / (13 : Rat))) = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((44995607654221317828611475620028788519345597000961428947021303949167433660192201510546013689843008114713729948129916220492897514997 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1791251546001208864524897423958390733181926291875178119000998855641023936722237277996125420096096648024806702261439238681435921 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (176788143552922813148673722414407172818393804515446532133379401217543495719271424037828855358265714609239766122506099554478625406167230976055878164768161049 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanH0) + ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanP6) / (13 : Rat))) = N3.frac (176788143552922813148673722414407172818393804515446532133379401217543495719271424037828855358265714609239766122506099554478625406167230976055878164768161049) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10299384483 : Int) * 549755813888 - (5149692241 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G011082P00AtanUp - q11EdgeS000G011082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((176788143552922813148673722414407172818393804515446532133379401217543495719271424037828855358265714609239766122506099554478625406167230976055878164768161049 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanH0) + ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P00AtanUp - q11EdgeS000G011082P00AtanDown)) = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P00AtanSeries.lo = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fdc737952d92ba2
  have hBridge52 : q11EdgeS000G011082P00AtanSeries.hi = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_008e3ad67e2f5375
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanH0) - ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanP6) / (13 : Rat))) = q11EdgeS000G011082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanH0) + ((q11EdgeS000G011082P00AtanDown * q11EdgeS000G011082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P00AtanUp - q11EdgeS000G011082P00AtanDown)) = q11EdgeS000G011082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_48e55e03a897988a : q11EdgeS000G011082P00AtanShifted.lo = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b0fc148b4e445ac2 : q11EdgeS000G011082P00AtanShifted.hi = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanShifted_exact : atanS q11EdgeS000G011082P00AtanReduced = q11EdgeS000G011082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P00AtanReduced q11EdgeS000G011082P00AtanRatio q11EdgeS000G011082P00AtanIndex q11EdgeS000G011082P00AtanSeries q11EdgeS000G011082P00AtanShifted
    q11EdgeS000G011082P00AtanIndex_exact q11EdgeS000G011082P00AtanRatio_exact q11EdgeS000G011082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P00AtanSeries.lo = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2fdc737952d92ba2
  have hBridge5 : q11EdgeS000G011082P00AtanSeries.hi = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_008e3ad67e2f5375
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P00AtanSeries.lo) = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P00AtanSeries.hi) = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P00AtanShifted.lo = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48e55e03a897988a
  have hBridge17 : q11EdgeS000G011082P00AtanShifted.hi = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0fc148b4e445ac2
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P00AtanSeries.lo) = q11EdgeS000G011082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P00AtanSeries.hi) = q11EdgeS000G011082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b0a3a34b3ff654b4 : q11EdgeS000G011082P00AtanPositive.lo = N3.frac (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_123638dbbf642f00 : q11EdgeS000G011082P00AtanPositive.hi = N3.frac (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G011082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P00AtanPositive_exact : atanP q11EdgeS000G011082P00AtanMagnitude = q11EdgeS000G011082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P00AtanMagnitude q11EdgeS000G011082P00AtanReduced q11EdgeS000G011082P00AtanShifted q11EdgeS000G011082P00AtanPositive
    q11EdgeS000G011082P00AtanReduced_exact q11EdgeS000G011082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P00AtanMagnitude = N3.frac (898487026299407854173) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (1 : Int) * 8416339675000000000 < (898487026299407854173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 890070686624407854172 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P00AtanShifted.lo = N3.frac (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_48e55e03a897988a
  have hBridge24 : q11EdgeS000G011082P00AtanShifted.hi = N3.frac (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0fc148b4e445ac2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (176788143570088238374379761240406202019569729349729442696897910188545781515941940392215615900052724913499409169490279743976154865191334255410558439624342809 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P00AtanShifted.hi) = N3.frac (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (176788143552922813148673710001033959030016373357907384101731620266794293024287059360906785765969833124135429609356938288528854594256784304281954102417228519 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P00AtanShifted.lo) = N3.frac (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P00AtanPositive.lo = N3.frac (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0a3a34b3ff654b4
  have hBridge46 : q11EdgeS000G011082P00AtanPositive.hi = N3.frac (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_123638dbbf642f00
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P00AtanShifted.hi) = q11EdgeS000G011082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P00AtanShifted.lo) = q11EdgeS000G011082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P00AtanValue_exact : atanI q11EdgeS000G011082P00AtanArgument = q11EdgeS000G011082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P00AtanArgument q11EdgeS000G011082P00AtanMagnitude q11EdgeS000G011082P00AtanPositive q11EdgeS000G011082P00AtanValue
    q11EdgeS000G011082P00AtanMagnitude_exact q11EdgeS000G011082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P00AtanArgument = N3.frac (898487026299407854173) (8416339675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8416339675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8416339674999999999 rfl
  have hInt7 : (0 : Int) * 8416339675000000000 ≤ (898487026299407854173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898487026299407854173 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P00AtanPositive.lo = N3.frac (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b0a3a34b3ff654b4
  have hBridge10 : q11EdgeS000G011082P00AtanPositive.hi = N3.frac (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_123638dbbf642f00
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716809742920 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52016492285015304687139609098153841227419284538716683252585757872461079114529779050911095913364705395107358652651343673099009467003381158712893655706705742201263275114496 rfl
  have hInt13 : (562091241242587048187084581039949490029337010812437754657735127791450580136117480753837585394969999027050913393168672201177925890412630994142194169864707673924650139944971 : Int) * 1099511627776 < ((1716809742920 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 307968566144383402673075551774891089953241460002322998002968098758130588021819257386386026422622483957582315874999885327414152938048883319039019247768494257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P00AtanPositive.lo) = N3.frac (1716809742920) 1099511627776 := root129_rdn_cert (1716809742920 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716809742922 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52016494264054352858177443038089123861951366087549718224554907037890664345576373202479488350168474354354667870037080268922413654849488787249034038691647210190240871350271 rfl
  have hInt17 : (562091241242914452692243462692710730754506947929513208397561128389189185534194697688497136102288762256367296686278153387493820633574998885954311303629301467970209020868597 : Int) * 1099511627776 ≤ (1716809742922 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307968564165344354502037717834955807318709378453489963030998949592701002790772663234817633985818714998335006657614148731590748750202775690502878864783552789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G011082P00AtanPositive.hi) = N3.frac (1716809742922) 1099511627776 := root129_rup_cert (1716809742922 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P00AtanValue.lo = N3.frac (214601217865) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G011082P00AtanValue.hi = N3.frac (858404871461) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716809742920 : Int) * 137438953472 = (214601217865 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P00AtanPositive.lo) = q11EdgeS000G011082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716809742922 : Int) * 549755813888 = (858404871461 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P00AtanPositive.hi) = q11EdgeS000G011082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P00 : EV := ⟨⟨((-128603462727 : Rat) / 274877906944), ((-514413850905 : Rat) / 1099511627776)⟩, ⟨((1689711427799 : Rat) / 2199023255552), ((211213928475 : Rat) / 274877906944)⟩, ⟨((214601217865 : Rat) / 137438953472), ((858404871461 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G011082P00AtU_exact : edge q11EdgeS000G011082P00U q11EdgeS000G011082Y = q11EdgeS000G011082P00 := by
  refine q11Edge082_exact q11EdgeS000G011082P00U q11EdgeS000G011082Y q11EdgeS000G011082P00LogArgument q11EdgeS000G011082P00AtanArgument q11EdgeS000G011082P00LogValue q11EdgeS000G011082P00AtanValue q11EdgeS000G011082P00
    q11EdgeS000G011082P00LogArgument_exact q11EdgeS000G011082P00AtanArgument_exact q11EdgeS000G011082P00LogValue_exact q11EdgeS000G011082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P00U = N3.frac (2695461078898223562519) (1250097254127377405000) := rfl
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
  have hInt18 : (0 : Int) * 1250097254127377405000 ≤ (2695461078898223562519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2695461078898223562519 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P00LogValue.lo = N3.frac (1689711427799) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082P00LogValue.hi = N3.frac (211213928475) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1689711427799 : Int) * (2199023255552 : Int) = (1689711427799 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.lo) = N3.frac (1689711427799) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (211213928475 : Int) * (274877906944 : Int) = (211213928475 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.hi) = N3.frac (211213928475) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P00AtanValue.lo = N3.frac (214601217865) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G011082P00AtanValue.hi = N3.frac (858404871461) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1689711427799 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-509311827753 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.lo) - (1 : Rat)) = N3.frac (-509311827753) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2695461078898223562519 : Int) * (-509311827753 : Int) * (2748992933527801330034865602560000 : Int) = (-1372830208730727582091362954789807 : Int) * 1250097254127377405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.lo) - (1 : Rat))) = N3.frac (-1372830208730727582091362954789807) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (536912682329648697272434688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (214601217865 : Int) * (536912682329648697272434688 : Int) = (16932719477067359005078125 : Int) * 250019450825475481 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.lo) = N3.frac (16932719477067359005078125) (536912682329648697272434688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (536912682329648697272434688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2748992933527801330034865602560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1372830208730727582091362954789807 : Int) * 536912682329648697272434688 + (16932719477067359005078125 : Int) * 2748992933527801330034865602560000) * (2748992933527801330034865602560000 : Int) = (-1286134685008142703985362954789807 : Int) * 2748992933527801330034865602560000 * 536912682329648697272434688 := rfl
  have hBridge57 : ((q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.lo)) = N3.frac (-1286134685008142703985362954789807) (2748992933527801330034865602560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((211213928475 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-63663978469 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.hi) - (1 : Rat)) = N3.frac (-63663978469) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2695461078898223562519 : Int) * (-63663978469 : Int) * (343624116690975166254358200320000 : Int) = (-171603776091004015126558091403411 : Int) * 1250097254127377405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.hi) - (1 : Rat))) = N3.frac (-171603776091004015126558091403411) (343624116690975166254358200320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (858404871461 : Int) * (2147650729318594789089738752 : Int) = (67730877908348339204765625 : Int) * 250019450825475481 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.hi) = N3.frac (67730877908348339204765625) (2147650729318594789089738752) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2147650729318594789089738752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343624116690975166254358200320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-171603776091004015126558091403411 : Int) * 2147650729318594789089738752 + (67730877908348339204765625 : Int) * 343624116690975166254358200320000) * (343624116690975166254358200320000 : Int) = (-160766835625668280853795591403411 : Int) * 343624116690975166254358200320000 * 2147650729318594789089738752 := rfl
  have hBridge77 : ((q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.hi)) = N3.frac (-160766835625668280853795591403411) (343624116690975166254358200320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2748992933527801330034865602560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-514413850908 : Int) * 2748992933527801330034865602560000 ≤ (-1286134685008142703985362954789807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2439939588154911618007632621600768 rfl
  have hInt80 : (-1286134685008142703985362954789807 : Int) * 1099511627776 < ((-514413850908 : Int)+1) * 2748992933527801330034865602560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309053345372889712027232980959231 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.lo))) = N3.frac (-514413850908) 1099511627776 := root129_rdn_cert (-514413850908 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343624116690975166254358200320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-514413850905 : Int)-1) * 343624116690975166254358200320000 < (-160766835625668280853795591403411 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2086359949655960193940601176063 rfl
  have hInt84 : (-160766835625668280853795591403411 : Int) * 1099511627776 ≤ (-514413850905 : Int) * 343624116690975166254358200320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341537756741319206060417599143936 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.hi))) = N3.frac (-514413850905) 1099511627776 := root129_rup_cert (-514413850905 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P00.g.lo = N3.frac (-128603462727) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-514413850908 : Int) * 274877906944 = (-128603462727 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.lo))) = q11EdgeS000G011082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P00.g.hi = N3.frac (-514413850905) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-514413850905 : Int) * 1099511627776 = (-514413850905 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P00AtanValue.hi))) = q11EdgeS000G011082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P00.l.lo = N3.frac (1689711427799) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1689711427799 : Int) * 2199023255552 = (1689711427799 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.lo) = q11EdgeS000G011082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P00.l.hi = N3.frac (211213928475) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (211213928475 : Int) * 274877906944 = (211213928475 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P00LogValue.hi) = q11EdgeS000G011082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P00.a.lo = N3.frac (214601217865) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214601217865 : Int) * 137438953472 = (214601217865 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G011082P00AtanValue.lo = q11EdgeS000G011082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P00.a.hi = N3.frac (858404871461) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (858404871461 : Int) * 549755813888 = (858404871461 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G011082P00AtanValue.hi = q11EdgeS000G011082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P00_exact : edge (q11EdgeS000G011082X - pinnedEdge 0) q11EdgeS000G011082Y = q11EdgeS000G011082P00 := by
  rw [q11EdgeS000G011082P00U_exact]
  exact q11EdgeS000G011082P00AtU_exact

end Li2Lean.P0.Q11Data
end
