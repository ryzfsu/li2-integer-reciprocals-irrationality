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
def q11EdgeS000G011082P01U : Rat := ((1269599461066150693447 : Rat) / 625048627063688702500)
def q11EdgeS000G011082P01LogArgument : Rat := ((1612042169779891493482207028377518968741809 : Rat) / 390685786194202201110129185826133506250000)
def q11EdgeS000G011082P01AtanArgument : Rat := ((1269599461066150693447 : Rat) / 12624509512500000000)
theorem q11EdgeS000G011082P01U_exact : q11EdgeS000G011082X - pinnedEdge 1 = q11EdgeS000G011082P01U := by
  have hBridge1 : q11EdgeS000G011082X = N3.frac (3007985392430067913769) (1250097254127377405000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250097254127377405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007985392430067913769 : Int) * 32 - (12 : Int) * 1250097254127377405000) * (625048627063688702500 : Int) = (1269599461066150693447 : Int) * 1250097254127377405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G011082X - pinnedEdge 1) = N3.frac (1269599461066150693447) (625048627063688702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G011082P01U = N3.frac (1269599461066150693447) (625048627063688702500) := rfl
  have hInt9 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1269599461066150693447 : Int) * 625048627063688702500 = (1269599461066150693447 : Int) * 625048627063688702500 := rfl
  have hBridge12 : (q11EdgeS000G011082X - pinnedEdge 1) = q11EdgeS000G011082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G011082P01LogArgument_exact : q11EdgeS000G011082P01U ^ 2 + q11EdgeS000G011082Y ^ 2 = q11EdgeS000G011082P01LogArgument := by
  have hBridge1 : q11EdgeS000G011082P01U = N3.frac (1269599461066150693447) (625048627063688702500) := rfl
  have hInt2 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1269599461066150693447 : Int) * (1269599461066150693447 : Int) * (390685786194202201110129185826133506250000 : Int) = (1611882791539460290494550778377518968741809 : Int) * 625048627063688702500 * 625048627063688702500 := rfl
  have hBridge6 : (q11EdgeS000G011082P01U * q11EdgeS000G011082P01U) = N3.frac (1611882791539460290494550778377518968741809) (390685786194202201110129185826133506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01U ^ 2) = (q11EdgeS000G011082P01U * q11EdgeS000G011082P01U) := pow_two q11EdgeS000G011082P01U
  have hBridge8 : (q11EdgeS000G011082P01U ^ 2) = N3.frac (1611882791539460290494550778377518968741809) (390685786194202201110129185826133506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt10 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5049803805000000 : Int) * (5049803805000000 : Int) * (62509725791072352177620669732181361 : Int) = (25500518468992478025000000000000 : Int) * 250019450825475481 * 250019450825475481 := rfl
  have hBridge14 : (q11EdgeS000G011082Y * q11EdgeS000G011082Y) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G011082Y ^ 2) = (q11EdgeS000G011082Y * q11EdgeS000G011082Y) := pow_two q11EdgeS000G011082Y
  have hBridge16 : (q11EdgeS000G011082Y ^ 2) = N3.frac (25500518468992478025000000000000) (62509725791072352177620669732181361) := hBridge15.trans hBridge14
  have hInt17 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62509725791072352177620669732181361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1611882791539460290494550778377518968741809 : Int) * 62509725791072352177620669732181361 + (25500518468992478025000000000000 : Int) * 390685786194202201110129185826133506250000) * (390685786194202201110129185826133506250000 : Int) = (1612042169779891493482207028377518968741809 : Int) * 390685786194202201110129185826133506250000 * 62509725791072352177620669732181361 := rfl
  have hBridge21 : ((q11EdgeS000G011082P01U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = N3.frac (1612042169779891493482207028377518968741809) (390685786194202201110129185826133506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G011082P01LogArgument = N3.frac (1612042169779891493482207028377518968741809) (390685786194202201110129185826133506250000) := rfl
  have hInt23 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1612042169779891493482207028377518968741809 : Int) * 390685786194202201110129185826133506250000 = (1612042169779891493482207028377518968741809 : Int) * 390685786194202201110129185826133506250000 := rfl
  have hBridge26 : ((q11EdgeS000G011082P01U ^ 2) + (q11EdgeS000G011082Y ^ 2)) = q11EdgeS000G011082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G011082P01AtanArgument_exact : q11EdgeS000G011082P01U / q11EdgeS000G011082Y = q11EdgeS000G011082P01AtanArgument := by
  have hBridge1 : q11EdgeS000G011082P01U = N3.frac (1269599461066150693447) (625048627063688702500) := rfl
  have hBridge2 : q11EdgeS000G011082Y = N3.frac (5049803805000000) (250019450825475481) := rfl
  have hInt3 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5049803805000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1269599461066150693447 : Int) * 250019450825475481 * (12624509512500000000 : Int) = (1269599461066150693447 : Int) * 625048627063688702500 * (5049803805000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G011082P01U / q11EdgeS000G011082Y) = N3.frac (1269599461066150693447) (12624509512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G011082P01AtanArgument = N3.frac (1269599461066150693447) (12624509512500000000) := rfl
  have hInt10 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1269599461066150693447 : Int) * 12624509512500000000 = (1269599461066150693447 : Int) * 12624509512500000000 := rfl
  have hBridge13 : (q11EdgeS000G011082P01U / q11EdgeS000G011082Y) = q11EdgeS000G011082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G011082P01LogK : Int := 2
def q11EdgeS000G011082P01LogDown : Rat := ((1134197335027 : Rat) / 1099511627776)
def q11EdgeS000G011082P01LogUp : Rat := ((283549333757 : Rat) / 274877906944)
def q11EdgeS000G011082P01LogY : Rat := ((34685707251 : Rat) / 2233708962803)
theorem q11EdgeS000G011082P01LogK_exact : logRed q11EdgeS000G011082P01LogArgument = q11EdgeS000G011082P01LogK := by
  have hBridge1 : q11EdgeS000G011082P01LogArgument = N3.frac (1612042169779891493482207028377518968741809) (390685786194202201110129185826133506250000) := rfl
  have hInt2 : (390685786194202201110129185826133506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (65220857359545071689726962896151570131089 : Int) * 1612042169779891493482207028377518968741809 + (-269113379928604393459996812801146119268724 : Int) * 390685786194202201110129185826133506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G011082P01LogArgument.num = (1612042169779891493482207028377518968741809 : Int) ∧ q11EdgeS000G011082P01LogArgument.den = (390685786194202201110129185826133506250000 : Nat) := N3.canonical hInt2 (65220857359545071689726962896151570131089) (-269113379928604393459996812801146119268724) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1612042169779891493482207028377518968741809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1612042169779891493482207028377518968741809 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1612042169779891493482207028377518968741809 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390685786194202201110129185826133506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390685786194202201110129185826133506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390685786194202201110129185826133506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1612042169779891493482207028377518968741809 : Int) * 1 * (1562743144776808804440516743304534025000000 : Int) = (1612042169779891493482207028377518968741809 : Int) * 390685786194202201110129185826133506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G011082P01LogArgument / pow2z (2 : Int)) = N3.frac (1612042169779891493482207028377518968741809) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1612042169779891493482207028377518968741809 : Int) * 3 ≤ (4 : Int) * 1562743144776808804440516743304534025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414846069767560737315445888085579193774573 rfl
  have hBridge42 : (q11EdgeS000G011082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1562743144776808804440516743304534025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562743144776808804440516743304534024999999 rfl
  have hInt45 : (2 : Int) * 1562743144776808804440516743304534025000000 ≤ (1612042169779891493482207028377518968741809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1710640219786056871565587598523488856225427 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G011082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G011082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G011082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1612042169779891493482207028377518968741809 : Int) - (Nat.log2 390685786194202201110129185826133506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G011082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G011082P01LogDown_exact : rdn (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK) = q11EdgeS000G011082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogArgument = N3.frac (1612042169779891493482207028377518968741809) (390685786194202201110129185826133506250000) := rfl
  have hInt10 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612042169779891493482207028377518968741809 : Int) * 1 * (1562743144776808804440516743304534025000000 : Int) = (1612042169779891493482207028377518968741809 : Int) * 390685786194202201110129185826133506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK) = N3.frac (1612042169779891493482207028377518968741809) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562743144776808804440516743304534025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1134197335027 : Int) * 1562743144776808804440516743304534025000000 ≤ (1612042169779891493482207028377518968741809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673670921333050265618168924577482581886784 rfl
  have hInt18 : (1612042169779891493482207028377518968741809 : Int) * 1099511627776 < ((1134197335027 : Int)+1) * 1562743144776808804440516743304534025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 889072223443758538822347818727051443113215 rfl
  have hBridge19 : (rdn (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK)) = N3.frac (1134197335027) 1099511627776 := root129_rdn_cert (1134197335027 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P01LogDown = N3.frac (1134197335027) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134197335027 : Int) * 1099511627776 = (1134197335027 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK)) = q11EdgeS000G011082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P01LogUp_exact : rup (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK) = q11EdgeS000G011082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G011082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G011082P01LogK]
  have hBridge8 : pow2z q11EdgeS000G011082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogArgument = N3.frac (1612042169779891493482207028377518968741809) (390685786194202201110129185826133506250000) := rfl
  have hInt10 : (390685786194202201110129185826133506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1562743144776808804440516743304534025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1612042169779891493482207028377518968741809 : Int) * 1 * (1562743144776808804440516743304534025000000 : Int) = (1612042169779891493482207028377518968741809 : Int) * 390685786194202201110129185826133506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK) = N3.frac (1612042169779891493482207028377518968741809) (1562743144776808804440516743304534025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1562743144776808804440516743304534025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1134197335028 : Int)-1) * 1562743144776808804440516743304534025000000 < (1612042169779891493482207028377518968741809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 673670921333050265618168924577482581886783 rfl
  have hInt18 : (1612042169779891493482207028377518968741809 : Int) * 1099511627776 ≤ (1134197335028 : Int) * 1562743144776808804440516743304534025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 889072223443758538822347818727051443113216 rfl
  have hBridge19 : (rup (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK)) = N3.frac (1134197335028) 1099511627776 := root129_rup_cert (1134197335028 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G011082P01LogUp = N3.frac (283549333757) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134197335028 : Int) * 274877906944 = (283549333757 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G011082P01LogArgument / pow2z q11EdgeS000G011082P01LogK)) = q11EdgeS000G011082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G011082P01LogY_exact : logCoordinate q11EdgeS000G011082P01LogDown = q11EdgeS000G011082P01LogY := by
  have hBridge1 : q11EdgeS000G011082P01LogDown = N3.frac (1134197335027) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1134197335027 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (34685707251 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G011082P01LogDown - (1 : Rat)) = N3.frac (34685707251) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1134197335027 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2233708962803 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G011082P01LogDown + (1 : Rat)) = N3.frac (2233708962803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34685707251 : Int) * 1099511627776 * (2233708962803 : Int) = (34685707251 : Int) * 1099511627776 * (2233708962803 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G011082P01LogDown - (1 : Rat)) / (q11EdgeS000G011082P01LogDown + (1 : Rat))) = N3.frac (34685707251) (2233708962803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G011082P01LogDown = ((q11EdgeS000G011082P01LogDown - (1 : Rat)) / (q11EdgeS000G011082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G011082P01LogDown = N3.frac (34685707251) (2233708962803) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt23 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34685707251 : Int) * 2233708962803 = (34685707251 : Int) * 2233708962803 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G011082P01LogDown = q11EdgeS000G011082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G011082P01LogH0 : Rat := ((1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668 : Rat) / 1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865)
def q11EdgeS000G011082P01LogH1 : Rat := ((238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409 : Rat) / 715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955)
def q11EdgeS000G011082P01LogH2 : Rat := ((9565882767492469805012808422078194696763896687021649909908441029499770259808 : Rat) / 47821175840877818459329046125746018619181004355099783983909264750498644804665)
def q11EdgeS000G011082P01LogH3 : Rat := ((273892720822823531943653885383044283115542608084775 : Rat) / 1916889473474644353314948942543112130290916589371037)
def q11EdgeS000G011082P01LogH4 : Rat := ((54894840920158513079577908 : Rat) / 493956117320138949724064091)
def q11EdgeS000G011082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P01LogP1 : Rat := ((1203098287502073977001 : Rat) / 4989455730506454037616809)
def q11EdgeS000G011082P01LogP2 : Rat := ((1447445489390423052606439272955600676954001 : Rat) / 24894668486683692900194142110949508185596319342481)
def q11EdgeS000G011082P01LogP3 : Rat := ((1741419189538219362146526427686394206133812396471430128808931001 : Rat) / 124210846339942385608646873053885762647223387935324114243920168183113363129)
def q11EdgeS000G011082P01LogP4 : Rat := ((2095098444756681293746030595990578242252571961265189810684659741649488977919469908001 : Rat) / 619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361)
def q11EdgeS000G011082P01LogP5 : Rat := ((2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001 : Rat) / 3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049)
def q11EdgeS000G011082P01LogP6 : Rat := ((3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001 : Rat) / 15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641)
theorem q11EdgeS000G011082P01LogH6_exact : hsum (q11EdgeS000G011082P01LogY ^ 2) 6 0 = q11EdgeS000G011082P01LogH6 := by
  have hBridge1 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt2 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge6 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge8 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G011082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G011082P01LogH5_exact : hsum (q11EdgeS000G011082P01LogY ^ 2) 5 1 = q11EdgeS000G011082P01LogH5 := by
  have hBridge1 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt2 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge6 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge8 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1203098287502073977001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4989455730506454037616809 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH6)) = q11EdgeS000G011082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 5 0 q11EdgeS000G011082P01LogH6 q11EdgeS000G011082P01LogH5 q11EdgeS000G011082P01LogH6_exact hBridge32
theorem q11EdgeS000G011082P01LogH4_exact : hsum (q11EdgeS000G011082P01LogY ^ 2) 4 2 = q11EdgeS000G011082P01LogH4 := by
  have hBridge1 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt2 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge6 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge8 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogH4 = N3.frac (54894840920158513079577908) (493956117320138949724064091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54884013035570994413784899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1203098287502073977001 : Int) * (1 : Int) * (54884013035570994413784899 : Int) = (1203098287502073977001 : Int) * 4989455730506454037616809 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH5) = N3.frac (1203098287502073977001) (54884013035570994413784899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54884013035570994413784899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (493956117320138949724064091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54884013035570994413784899 + (1203098287502073977001 : Int) * 9) * (493956117320138949724064091 : Int) = (54894840920158513079577908 : Int) * 9 * 54884013035570994413784899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH5)) = N3.frac (54894840920158513079577908) (493956117320138949724064091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (493956117320138949724064091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (493956117320138949724064091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54894840920158513079577908 : Int) * 493956117320138949724064091 = (54894840920158513079577908 : Int) * 493956117320138949724064091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH5)) = q11EdgeS000G011082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 4 1 q11EdgeS000G011082P01LogH5 q11EdgeS000G011082P01LogH4 q11EdgeS000G011082P01LogH5_exact hBridge32
theorem q11EdgeS000G011082P01LogH3_exact : hsum (q11EdgeS000G011082P01LogY ^ 2) 3 3 = q11EdgeS000G011082P01LogH3 := by
  have hBridge1 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt2 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge6 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge8 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogH3 = N3.frac (273892720822823531943653885383044283115542608084775) (1916889473474644353314948942543112130290916589371037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P01LogH4 = N3.frac (54894840920158513079577908) (493956117320138949724064091) := rfl
  have hInt19 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (493956117320138949724064091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273841353353520621902135563220444590041559512767291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1203098287502073977001 : Int) * (54894840920158513079577908 : Int) * (273841353353520621902135563220444590041559512767291 : Int) = (7338209900415720216903166085670439140442188212 : Int) * 4989455730506454037616809 * 493956117320138949724064091 := rfl
  have hBridge23 : ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH4) = N3.frac (7338209900415720216903166085670439140442188212) (273841353353520621902135563220444590041559512767291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273841353353520621902135563220444590041559512767291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1916889473474644353314948942543112130290916589371037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 273841353353520621902135563220444590041559512767291 + (7338209900415720216903166085670439140442188212 : Int) * 7) * (1916889473474644353314948942543112130290916589371037 : Int) = (273892720822823531943653885383044283115542608084775 : Int) * 7 * 273841353353520621902135563220444590041559512767291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH4)) = N3.frac (273892720822823531943653885383044283115542608084775) (1916889473474644353314948942543112130290916589371037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1916889473474644353314948942543112130290916589371037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1916889473474644353314948942543112130290916589371037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (273892720822823531943653885383044283115542608084775 : Int) * 1916889473474644353314948942543112130290916589371037 = (273892720822823531943653885383044283115542608084775 : Int) * 1916889473474644353314948942543112130290916589371037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH4)) = q11EdgeS000G011082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 3 2 q11EdgeS000G011082P01LogH4 q11EdgeS000G011082P01LogH3 q11EdgeS000G011082P01LogH4_exact hBridge32
theorem q11EdgeS000G011082P01LogH2_exact : hsum (q11EdgeS000G011082P01LogY ^ 2) 2 4 = q11EdgeS000G011082P01LogH2 := by
  have hBridge1 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt2 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge6 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge8 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogH2 = N3.frac (9565882767492469805012808422078194696763896687021649909908441029499770259808) (47821175840877818459329046125746018619181004355099783983909264750498644804665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P01LogH3 = N3.frac (273892720822823531943653885383044283115542608084775) (1916889473474644353314948942543112130290916589371037) := rfl
  have hInt19 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1916889473474644353314948942543112130290916589371037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9564235168175563691865809225149203723836200871019956796781852950099728960933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1203098287502073977001 : Int) * (273892720822823531943653885383044283115542608084775 : Int) * (9564235168175563691865809225149203723836200871019956796781852950099728960933 : Int) = (329519863381222629399839385798194585539163200338622625317615880008259775 : Int) * 4989455730506454037616809 * 1916889473474644353314948942543112130290916589371037 := rfl
  have hBridge23 : ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH3) = N3.frac (329519863381222629399839385798194585539163200338622625317615880008259775) (9564235168175563691865809225149203723836200871019956796781852950099728960933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9564235168175563691865809225149203723836200871019956796781852950099728960933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47821175840877818459329046125746018619181004355099783983909264750498644804665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9564235168175563691865809225149203723836200871019956796781852950099728960933 + (329519863381222629399839385798194585539163200338622625317615880008259775 : Int) * 5) * (47821175840877818459329046125746018619181004355099783983909264750498644804665 : Int) = (9565882767492469805012808422078194696763896687021649909908441029499770259808 : Int) * 5 * 9564235168175563691865809225149203723836200871019956796781852950099728960933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH3)) = N3.frac (9565882767492469805012808422078194696763896687021649909908441029499770259808) (47821175840877818459329046125746018619181004355099783983909264750498644804665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47821175840877818459329046125746018619181004355099783983909264750498644804665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47821175840877818459329046125746018619181004355099783983909264750498644804665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9565882767492469805012808422078194696763896687021649909908441029499770259808 : Int) * 47821175840877818459329046125746018619181004355099783983909264750498644804665 = (9565882767492469805012808422078194696763896687021649909908441029499770259808 : Int) * 47821175840877818459329046125746018619181004355099783983909264750498644804665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH3)) = q11EdgeS000G011082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 2 3 q11EdgeS000G011082P01LogH3 q11EdgeS000G011082P01LogH2 q11EdgeS000G011082P01LogH3_exact hBridge32
theorem q11EdgeS000G011082P01LogH1_exact : hsum (q11EdgeS000G011082P01LogY ^ 2) 1 5 = q11EdgeS000G011082P01LogH1 := by
  have hBridge1 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt2 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge6 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge8 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogH1 = N3.frac (238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409) (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P01LogH2 = N3.frac (9565882767492469805012808422078194696763896687021649909908441029499770259808) (47821175840877818459329046125746018619181004355099783983909264750498644804665) := rfl
  have hInt19 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47821175840877818459329046125746018619181004355099783983909264750498644804665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (238601639838824627129995053579254095171982920464844233208111592061206016511793441086291984285925613985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1203098287502073977001 : Int) * (9565882767492469805012808422078194696763896687021649909908441029499770259808 : Int) * (238601639838824627129995053579254095171982920464844233208111592061206016511793441086291984285925613985 : Int) = (11508697176015790512410410340984136749946035172407358972891397681488134409929382164853625586675808 : Int) * 4989455730506454037616809 * 47821175840877818459329046125746018619181004355099783983909264750498644804665 := rfl
  have hBridge23 : ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH2) = N3.frac (11508697176015790512410410340984136749946035172407358972891397681488134409929382164853625586675808) (238601639838824627129995053579254095171982920464844233208111592061206016511793441086291984285925613985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238601639838824627129995053579254095171982920464844233208111592061206016511793441086291984285925613985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 238601639838824627129995053579254095171982920464844233208111592061206016511793441086291984285925613985 + (11508697176015790512410410340984136749946035172407358972891397681488134409929382164853625586675808 : Int) * 3) * (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 : Int) = (238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409 : Int) * 3 * 238601639838824627129995053579254095171982920464844233208111592061206016511793441086291984285925613985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH2)) = N3.frac (238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409) (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409 : Int) * 715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 = (238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409 : Int) * 715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH2)) = q11EdgeS000G011082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 1 4 q11EdgeS000G011082P01LogH2 q11EdgeS000G011082P01LogH1 q11EdgeS000G011082P01LogH2_exact hBridge32
theorem q11EdgeS000G011082P01LogH0_exact : hsum (q11EdgeS000G011082P01LogY ^ 2) 0 6 = q11EdgeS000G011082P01LogH0 := by
  have hBridge1 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt2 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge6 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge8 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G011082P01LogH0 = N3.frac (1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668) (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G011082P01LogH1 = N3.frac (238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409) (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955) := rfl
  have hInt19 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1203098287502073977001 : Int) * (238636165930352674501532284810277047582232758570361455285030266254250480915023229232786545162685641409 : Int) * (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) = (95700920855622690961194926398647198481565247835842182835643817671558611952238700676198792983692684749938881637058399744803 : Int) * 4989455730506454037616809 * 715804919516473881389985160737762285515948761394532699624334776183618049535380323258875952857776841955 := rfl
  have hBridge23 : ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH1) = N3.frac (95700920855622690961194926398647198481565247835842182835643817671558611952238700676198792983692684749938881637058399744803) (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 + (95700920855622690961194926398647198481565247835842182835643817671558611952238700676198792983692684749938881637058399744803 : Int) * 1) * (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) = (1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668 : Int) * 1 * 1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH1)) = N3.frac (1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668) (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668 : Int) * 1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 = (1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668 : Int) * 1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G011082P01LogY ^ 2) * q11EdgeS000G011082P01LogH1)) = q11EdgeS000G011082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 0 5 q11EdgeS000G011082P01LogH1 q11EdgeS000G011082P01LogH0 q11EdgeS000G011082P01LogH1_exact hBridge32
theorem q11EdgeS000G011082P01LogP0_exact : (q11EdgeS000G011082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P01LogP0 := by
  have hBridge1 : q11EdgeS000G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G011082P01LogP1_exact : (q11EdgeS000G011082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P01LogP1 := by
  have hBridge1 : q11EdgeS000G011082P01LogP1 = N3.frac (1203098287502073977001) (4989455730506454037616809) := rfl
  have hBridge2 : q11EdgeS000G011082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt4 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge8 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge10 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1203098287502073977001 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 1 * 4989455730506454037616809 := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogP0 * (q11EdgeS000G011082P01LogY ^ 2)) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1203098287502073977001 : Int) * 4989455730506454037616809 = (1203098287502073977001 : Int) * 4989455730506454037616809 := rfl
  have hBridge19 : (q11EdgeS000G011082P01LogP0 * (q11EdgeS000G011082P01LogY ^ 2)) = q11EdgeS000G011082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 0 q11EdgeS000G011082P01LogP0 q11EdgeS000G011082P01LogP1 q11EdgeS000G011082P01LogP0_exact hBridge19
theorem q11EdgeS000G011082P01LogP2_exact : (q11EdgeS000G011082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P01LogP2 := by
  have hBridge1 : q11EdgeS000G011082P01LogP2 = N3.frac (1447445489390423052606439272955600676954001) (24894668486683692900194142110949508185596319342481) := rfl
  have hBridge2 : q11EdgeS000G011082P01LogP1 = N3.frac (1203098287502073977001) (4989455730506454037616809) := rfl
  have hBridge3 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt4 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge8 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge10 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge9.trans hBridge8
  have hInt11 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24894668486683692900194142110949508185596319342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1203098287502073977001 : Int) * (1203098287502073977001 : Int) * (24894668486683692900194142110949508185596319342481 : Int) = (1447445489390423052606439272955600676954001 : Int) * 4989455730506454037616809 * 4989455730506454037616809 := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogP1 * (q11EdgeS000G011082P01LogY ^ 2)) = N3.frac (1447445489390423052606439272955600676954001) (24894668486683692900194142110949508185596319342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24894668486683692900194142110949508185596319342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24894668486683692900194142110949508185596319342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1447445489390423052606439272955600676954001 : Int) * 24894668486683692900194142110949508185596319342481 = (1447445489390423052606439272955600676954001 : Int) * 24894668486683692900194142110949508185596319342481 := rfl
  have hBridge19 : (q11EdgeS000G011082P01LogP1 * (q11EdgeS000G011082P01LogY ^ 2)) = q11EdgeS000G011082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 1 q11EdgeS000G011082P01LogP1 q11EdgeS000G011082P01LogP2 q11EdgeS000G011082P01LogP1_exact hBridge19
theorem q11EdgeS000G011082P01LogP3_exact : (q11EdgeS000G011082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P01LogP3 := by
  have hBridge1 : q11EdgeS000G011082P01LogP3 = N3.frac (1741419189538219362146526427686394206133812396471430128808931001) (124210846339942385608646873053885762647223387935324114243920168183113363129) := rfl
  have hBridge2 : q11EdgeS000G011082P01LogP2 = N3.frac (1447445489390423052606439272955600676954001) (24894668486683692900194142110949508185596319342481) := rfl
  have hBridge3 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt4 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge8 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge10 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge9.trans hBridge8
  have hInt11 : (24894668486683692900194142110949508185596319342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124210846339942385608646873053885762647223387935324114243920168183113363129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1447445489390423052606439272955600676954001 : Int) * (1203098287502073977001 : Int) * (124210846339942385608646873053885762647223387935324114243920168183113363129 : Int) = (1741419189538219362146526427686394206133812396471430128808931001 : Int) * 24894668486683692900194142110949508185596319342481 * 4989455730506454037616809 := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogP2 * (q11EdgeS000G011082P01LogY ^ 2)) = N3.frac (1741419189538219362146526427686394206133812396471430128808931001) (124210846339942385608646873053885762647223387935324114243920168183113363129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124210846339942385608646873053885762647223387935324114243920168183113363129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124210846339942385608646873053885762647223387935324114243920168183113363129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1741419189538219362146526427686394206133812396471430128808931001 : Int) * 124210846339942385608646873053885762647223387935324114243920168183113363129 = (1741419189538219362146526427686394206133812396471430128808931001 : Int) * 124210846339942385608646873053885762647223387935324114243920168183113363129 := rfl
  have hBridge19 : (q11EdgeS000G011082P01LogP2 * (q11EdgeS000G011082P01LogY ^ 2)) = q11EdgeS000G011082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 2 q11EdgeS000G011082P01LogP2 q11EdgeS000G011082P01LogP3 q11EdgeS000G011082P01LogP2_exact hBridge19
theorem q11EdgeS000G011082P01LogP4_exact : (q11EdgeS000G011082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P01LogP4 := by
  have hBridge1 : q11EdgeS000G011082P01LogP4 = N3.frac (2095098444756681293746030595990578242252571961265189810684659741649488977919469908001) (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361) := rfl
  have hBridge2 : q11EdgeS000G011082P01LogP3 = N3.frac (1741419189538219362146526427686394206133812396471430128808931001) (124210846339942385608646873053885762647223387935324114243920168183113363129) := rfl
  have hBridge3 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt4 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge8 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge10 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge9.trans hBridge8
  have hInt11 : (124210846339942385608646873053885762647223387935324114243920168183113363129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1741419189538219362146526427686394206133812396471430128808931001 : Int) * (1203098287502073977001 : Int) * (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 : Int) = (2095098444756681293746030595990578242252571961265189810684659741649488977919469908001 : Int) * 124210846339942385608646873053885762647223387935324114243920168183113363129 * 4989455730506454037616809 := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogP3 * (q11EdgeS000G011082P01LogY ^ 2)) = N3.frac (2095098444756681293746030595990578242252571961265189810684659741649488977919469908001) (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2095098444756681293746030595990578242252571961265189810684659741649488977919469908001 : Int) * 619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 = (2095098444756681293746030595990578242252571961265189810684659741649488977919469908001 : Int) * 619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 := rfl
  have hBridge19 : (q11EdgeS000G011082P01LogP3 * (q11EdgeS000G011082P01LogY ^ 2)) = q11EdgeS000G011082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 3 q11EdgeS000G011082P01LogP3 q11EdgeS000G011082P01LogP4 q11EdgeS000G011082P01LogP3_exact hBridge19
theorem q11EdgeS000G011082P01LogP5_exact : (q11EdgeS000G011082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P01LogP5 := by
  have hBridge1 : q11EdgeS000G011082P01LogP5 = N3.frac (2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001) (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049) := rfl
  have hBridge2 : q11EdgeS000G011082P01LogP4 = N3.frac (2095098444756681293746030595990578242252571961265189810684659741649488977919469908001) (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361) := rfl
  have hBridge3 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt4 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge8 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge10 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge9.trans hBridge8
  have hInt11 : (619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2095098444756681293746030595990578242252571961265189810684659741649488977919469908001 : Int) * (1203098287502073977001 : Int) * (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 : Int) = (2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001 : Int) * 619744519061882148389597541764296351096059533674920086254835304055080562368294652172186972171235361 * 4989455730506454037616809 := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogP4 * (q11EdgeS000G011082P01LogY ^ 2)) = N3.frac (2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001) (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001 : Int) * 3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 = (2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001 : Int) * 3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 := rfl
  have hBridge19 : (q11EdgeS000G011082P01LogP4 * (q11EdgeS000G011082P01LogY ^ 2)) = q11EdgeS000G011082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 4 q11EdgeS000G011082P01LogP4 q11EdgeS000G011082P01LogP5 q11EdgeS000G011082P01LogP4_exact hBridge19
theorem q11EdgeS000G011082P01LogP6_exact : (q11EdgeS000G011082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P01LogP6 := by
  have hBridge1 : q11EdgeS000G011082P01LogP6 = N3.frac (3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001) (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641) := rfl
  have hBridge2 : q11EdgeS000G011082P01LogP5 = N3.frac (2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001) (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049) := rfl
  have hBridge3 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hInt4 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge8 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge10 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge9.trans hBridge8
  have hInt11 : (3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2520609351035021804678390096003185241979956251155789035277924804227952142952731201167393625706805659885001 : Int) * (1203098287502073977001 : Int) * (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 : Int) = (3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001 : Int) * 3092187842083274223836965391077967928292169280330520575301492356266557281511686852839438528923061180406671807973569868783049 * 4989455730506454037616809 := rfl
  have hBridge15 : (q11EdgeS000G011082P01LogP5 * (q11EdgeS000G011082P01LogY ^ 2)) = N3.frac (3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001) (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001 : Int) * 15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 = (3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001 : Int) * 15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 := rfl
  have hBridge19 : (q11EdgeS000G011082P01LogP5 * (q11EdgeS000G011082P01LogY ^ 2)) = q11EdgeS000G011082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01LogY ^ 2) 5 q11EdgeS000G011082P01LogP5 q11EdgeS000G011082P01LogP6 q11EdgeS000G011082P01LogP5_exact hBridge19
def q11EdgeS000G011082P01LogPositive : QI := ⟨((1558396611693 : Rat) / 1099511627776), ((779198305847 : Rat) / 549755813888)⟩
theorem q11EdgeS000G011082P01LogPositive_exact : logPos q11EdgeS000G011082P01LogArgument q11EdgeS000G011082P01LogK = q11EdgeS000G011082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G011082P01LogArgument q11EdgeS000G011082P01LogK q11EdgeS000G011082P01LogDown q11EdgeS000G011082P01LogUp q11EdgeS000G011082P01LogY q11EdgeS000G011082P01LogH0 q11EdgeS000G011082P01LogP6 q11EdgeS000G011082P01LogPositive
    q11EdgeS000G011082P01LogDown_exact q11EdgeS000G011082P01LogUp_exact q11EdgeS000G011082P01LogY_exact q11EdgeS000G011082P01LogH0_exact q11EdgeS000G011082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P01LogDown = N3.frac (1134197335027) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P01LogUp = N3.frac (283549333757) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G011082P01LogY = N3.frac (34685707251) (2233708962803) := rfl
  have hBridge7 : q11EdgeS000G011082P01LogH0 = N3.frac (1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668) (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865) := rfl
  have hBridge8 : q11EdgeS000G011082P01LogP6 = N3.frac (3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001) (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1134197335027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1134197335026 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G011082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2233708962803 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2233708962802 rfl
  have hInt15 : (0 : Int) * 2233708962803 ≤ (34685707251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34685707251 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G011082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34685707251 : Int) * (1190588020122916198868192870491416299590966738175086263673910200980296111993951677043860032428362247141318584951461457881218668 : Int) * (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 : Int) = (41296387522531168310347835441270622275981983324419408123464644957665124159915717752583826171829539533724288063751966172677617449364161668 : Int) * 2233708962803 * 1190492319202060576177231675565017652392485172927250421491074557162624553381999438343183833635378554456568646069824399481473865 := rfl
  have hBridge21 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0) = N3.frac (41296387522531168310347835441270622275981983324419408123464644957665124159915717752583826171829539533724288063751966172677617449364161668) (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (41296387522531168310347835441270622275981983324419408123464644957665124159915717752583826171829539533724288063751966172677617449364161668 : Int) * (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 : Int) = (82592775045062336620695670882541244551963966648838816246929289915330248319831435505167652343659079067448576127503932345355234898728323336 : Int) * 1 * 2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) = N3.frac (82592775045062336620695670882541244551963966648838816246929289915330248319831435505167652343659079067448576127503932345355234898728323336) (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (34462408715331833853804329862934610990671586105265268129802144632894567371442468969191076260651708052506295176193283928639869585614761435236120944297856371166723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34685707251 : Int) * (3032540793691948771556282783526829254432175263305058733022031704647596376505362301878121900667630145233782067343565620378862001 : Int) * (34462408715331833853804329862934610990671586105265268129802144632894567371442468969191076260651708052506295176193283928639869585614761435236120944297856371166723 : Int) = (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251 : Int) * 2233708962803 * 15428334348484778730977331567853472999444968554820598145713668995829766997098687411955161537670238947520099219324636552862694040471875100413016670641 := rfl
  have hBridge31 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) = N3.frac (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251) (34462408715331833853804329862934610990671586105265268129802144632894567371442468969191076260651708052506295176193283928639869585614761435236120944297856371166723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2233708962803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (34685707251 : Int) * (34685707251 : Int) * (4989455730506454037616809 : Int) = (1203098287502073977001 : Int) * 2233708962803 * 2233708962803 := rfl
  have hBridge36 : (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) = N3.frac (1203098287502073977001) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G011082P01LogY ^ 2) = (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogY) := pow_two q11EdgeS000G011082P01LogY
  have hBridge38 : (q11EdgeS000G011082P01LogY ^ 2) = N3.frac (1203098287502073977001) (4989455730506454037616809) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4989455730506454037616809 - (1203098287502073977001 : Int) * 1) * (4989455730506454037616809 : Int) = (4988252632218951963639808 : Int) * 1 * 4989455730506454037616809 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2)) = N3.frac (4988252632218951963639808) (4989455730506454037616809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (34462408715331833853804329862934610990671586105265268129802144632894567371442468969191076260651708052506295176193283928639869585614761435236120944297856371166723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4989455730506454037616809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34454098858075238109284676830485699931813593203847269281745085809233617366572398849427274226349871562453042258233000078933505200056334827566918664680135381221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4988252632218951963639808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251 : Int) * 4989455730506454037616809 * (34454098858075238109284676830485699931813593203847269281745085809233617366572398849427274226349871562453042258233000078933505200056334827566918664680135381221376 : Int) = (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251 : Int) * 34462408715331833853804329862934610990671586105265268129802144632894567371442468969191076260651708052506295176193283928639869585614761435236120944297856371166723 * (4988252632218951963639808 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))) = N3.frac (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251) (34454098858075238109284676830485699931813593203847269281745085809233617366572398849427274226349871562453042258233000078933505200056334827566918664680135381221376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34454098858075238109284676830485699931813593203847269281745085809233617366572398849427274226349871562453042258233000078933505200056334827566918664680135381221376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251 : Int) * (17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 : Int) = (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251 : Int) * 1 * 34454098858075238109284676830485699931813593203847269281745085809233617366572398849427274226349871562453042258233000078933505200056334827566918664680135381221376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2)))) = N3.frac (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251) (17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G011082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G011082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G011082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G011082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((283549333757 : Int) * 1099511627776 - (1134197335027 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G011082P01LogUp - q11EdgeS000G011082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1134197335027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1134197335027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1134197335027 : Int) = (1 : Int) * 1099511627776 * (1134197335027 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G011082P01LogUp - q11EdgeS000G011082P01LogDown) / q11EdgeS000G011082P01LogDown) = N3.frac (1) (1134197335027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((82592775045062336620695670882541244551963966648838816246929289915330248319831435505167652343659079067448576127503932345355234898728323336 : Int) * 17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 - (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251 : Int) * 2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595) * (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) = (205996813760399984765375751572125001572231292796566294285564025844993469815223295554098826672994752192740903464842504746905357357959071640110784318376782415818109 : Int) * 2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 * 17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) = N3.frac (205996813760399984765375751572125001572231292796566294285564025844993469815223295554098826672994752192740903464842504746905357357959071640110784318376782415818109) (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G011082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((205996813760399984765375751572125001572231292796566294285564025844993469815223295554098826672994752192740903464842504746905357357959071640110784318376782415818109 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880) * (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 : Int) = (896499155465189530739676994164313398137466644632624756192477401834739533013226730161823221618833063841483171445034294883589227424236367191222432305910330618895717822464567636717 : Int) * 6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) + ((q11EdgeS000G011082P01LogK : Rat) * L2.lo)) = N3.frac (896499155465189530739676994164313398137466644632624756192477401834739533013226730161823221618833063841483171445034294883589227424236367191222432305910330618895717822464567636717) (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((82592775045062336620695670882541244551963966648838816246929289915330248319831435505167652343659079067448576127503932345355234898728323336 : Int) * 17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 + (105185822196714122565890300299183004823497025418123109920963158240647024036273371234636023728249120669521577743412484346969407075214069251 : Int) * 2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595) * (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) = (205996813760399984765456744655216471446607028327796665199278118554565424609862437185944124881502682688591573203113256569820888972821499253057950761824697249141379 : Int) * 2659213363549772730193220736730173379316004047090884634363472729801668625732207071271881709794438735761451403722997461682105318002901643595 * 17227049429037619054642338415242849965906796601923634640872542904616808683286199424713637113174935781226521129116500039466752600028167413783459332340067690610688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) = N3.frac (205996813760399984765456744655216471446607028327796665199278118554565424609862437185944124881502682688591573203113256569820888972821499253057950761824697249141379) (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1134197335027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((205996813760399984765456744655216471446607028327796665199278118554565424609862437185944124881502682688591573203113256569820888972821499253057950761824697249141379 : Int) * 1134197335027 + (1 : Int) * 6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880) * (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) = (205996813766247656793377350015555679037091570095769549797887523198047041583423274978583660715109171299380783956532018521300475144221514863554023769105425758130819 : Int) * 6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 * 1134197335027 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) + ((q11EdgeS000G011082P01LogUp - q11EdgeS000G011082P01LogDown) / q11EdgeS000G011082P01LogDown)) = N3.frac (205996813766247656793377350015555679037091570095769549797887523198047041583423274978583660715109171299380783956532018521300475144221514863554023769105425758130819) (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G011082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((205996813766247656793377350015555679037091570095769549797887523198047041583423274978583660715109171299380783956532018521300475144221514863554023769105425758130819 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880) * (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 : Int) = (896499155465747208203329264147966432742200576925461922977342946224133794415516295959728168587697961823476787651092245315979396477855956830297963211896194519168656902312080084243 : Int) * 6632414030179483336037300289868497236874116691740599336735929018277471343065186778514750288572350275772210634709852515194699751010844454306631842950926060885114880 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) + ((q11EdgeS000G011082P01LogUp - q11EdgeS000G011082P01LogDown) / q11EdgeS000G011082P01LogDown)) + ((q11EdgeS000G011082P01LogK : Rat) * L2.hi)) = N3.frac (896499155465747208203329264147966432742200576925461922977342946224133794415516295959728168587697961823476787651092245315979396477855956830297963211896194519168656902312080084243) (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1558396611693 : Int) * 632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 ≤ (896499155465189530739676994164313398137466644632624756192477401834739533013226730161823221618833063841483171445034294883589227424236367191222432305910330618895717822464567636717 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11241296251567137649698433634231889343710410884696397443510309931034223120986155191687173958535034279145003088398027200659058726375790116257933127830430189990942330758094651392 rfl
  have hInt114 : (896499155465189530739676994164313398137466644632624756192477401834739533013226730161823221618833063841483171445034294883589227424236367191222432305910330618895717822464567636717 : Int) * 1099511627776 < ((1558396611693 : Int)+1) * 632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621274995383896895099220127334977518164578610773304485347620616036894791377265452561565836655130572770054161751332475423347188890472626622884660537380871698009057669241905348607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) + ((q11EdgeS000G011082P01LogK : Rat) * L2.lo))) = N3.frac (1558396611693) 1099511627776 := root129_rdn_cert (1558396611693 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1558396611694 : Int)-1) * 632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 < (896499155465747208203329264147966432742200576925461922977342946224133794415516295959728168587697961823476787651092245315979396477855956830297963211896194519168656902312080084243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624414152085865581413471422687294540022475567824211510322778654995683086875710647451288345168513526642535515192035837685755487467457112368171172162525808556812991374492138733567 rfl
  have hInt118 : (896499155465747208203329264147966432742200576925461922977342946224133794415516295959728168587697961823476787651092245315979396477855956830297963211896194519168656902312080084243 : Int) * 1099511627776 ≤ (1558396611694 : Int) * 632516291635464032748918560969209407508289021658000882791130925967929014498251607753253010613665607049199164839730502624006247616848416739142593665211301888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8102139549598451335447138281914867485813453833789372468352270972245927622540960301964665445152080406663649647694664938250760149391304370971421502685493331187008625507861266432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) + ((q11EdgeS000G011082P01LogUp - q11EdgeS000G011082P01LogDown) / q11EdgeS000G011082P01LogDown)) + ((q11EdgeS000G011082P01LogK : Rat) * L2.hi))) = N3.frac (1558396611694) 1099511627776 := root129_rup_cert (1558396611694 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G011082P01LogPositive.lo = N3.frac (1558396611693) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G011082P01LogPositive.hi = N3.frac (779198305847) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1558396611693 : Int) * 1099511627776 = (1558396611693 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) - ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) + ((q11EdgeS000G011082P01LogK : Rat) * L2.lo))) = q11EdgeS000G011082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1558396611694 : Int) * 549755813888 = (779198305847 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogH0)) + ((2 : Rat) * ((q11EdgeS000G011082P01LogY * q11EdgeS000G011082P01LogP6) / ((1 : Rat) - (q11EdgeS000G011082P01LogY ^ 2))))) + ((q11EdgeS000G011082P01LogUp - q11EdgeS000G011082P01LogDown) / q11EdgeS000G011082P01LogDown)) + ((q11EdgeS000G011082P01LogK : Rat) * L2.hi))) = q11EdgeS000G011082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G011082P01LogValue : QI := ⟨((1558396611693 : Rat) / 1099511627776), ((779198305847 : Rat) / 549755813888)⟩
theorem q11EdgeS000G011082P01LogValue_exact : logI q11EdgeS000G011082P01LogArgument = q11EdgeS000G011082P01LogValue := by
  refine q11LogI082_exact q11EdgeS000G011082P01LogArgument q11EdgeS000G011082P01LogK q11EdgeS000G011082P01LogPositive q11EdgeS000G011082P01LogValue q11EdgeS000G011082P01LogK_exact q11EdgeS000G011082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P01LogArgument = N3.frac (1612042169779891493482207028377518968741809) (390685786194202201110129185826133506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390685786194202201110129185826133506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390685786194202201110129185826133506249999 rfl
  have hInt7 : (0 : Int) * 390685786194202201110129185826133506250000 < (1612042169779891493482207028377518968741809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1612042169779891493482207028377518968741808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G011082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P01LogPositive.lo = N3.frac (1558396611693) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G011082P01LogPositive.hi = N3.frac (779198305847) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G011082P01LogValue.lo = N3.frac (1558396611693) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G011082P01LogValue.hi = N3.frac (779198305847) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1558396611693 : Int) * 1099511627776 = (1558396611693 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G011082P01LogPositive.lo = q11EdgeS000G011082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (779198305847 : Int) * 549755813888 = (779198305847 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G011082P01LogPositive.hi = q11EdgeS000G011082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G011082P01AtanMagnitude : Rat := ((1269599461066150693447 : Rat) / 12624509512500000000)
def q11EdgeS000G011082P01AtanReduced : Rat := ((12624509512500000000 : Rat) / 1269599461066150693447)
def q11EdgeS000G011082P01AtanRatio : Rat := ((12624509512500000000 : Rat) / 1269599461066150693447)
def q11EdgeS000G011082P01AtanDown : Rat := ((10933208015 : Rat) / 1099511627776)
def q11EdgeS000G011082P01AtanUp : Rat := ((683325501 : Rat) / 68719476736)
def q11EdgeS000G011082P01AtanIndex : Nat := 0
theorem q11EdgeS000G011082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G011082P01AtanArgument = q11EdgeS000G011082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS000G011082P01AtanArgument = N3.frac (1269599461066150693447) (12624509512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt5 : (0 : Int) * 12624509512500000000 ≤ (1269599461066150693447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269599461066150693447 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G011082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G011082P01AtanMagnitude = N3.frac (1269599461066150693447) (12624509512500000000) := rfl
  have hInt8 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269599461066150693447 : Int) * 12624509512500000000 = (1269599461066150693447 : Int) * 12624509512500000000 := rfl
  have hBridge11 : q11EdgeS000G011082P01AtanArgument = q11EdgeS000G011082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G011082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS000G011082P01AtanMagnitude = q11EdgeS000G011082P01AtanReduced := by
  have hBridge1 : q11EdgeS000G011082P01AtanMagnitude = N3.frac (1269599461066150693447) (12624509512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt5 : (1 : Int) * 12624509512500000000 < (1269599461066150693447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256974951553650693446 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12624509512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12624509512500000000 * (1269599461066150693447 : Int) = (12624509512500000000 : Int) * 1 * (1269599461066150693447 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G011082P01AtanMagnitude) = N3.frac (12624509512500000000) (1269599461066150693447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G011082P01AtanReduced = N3.frac (12624509512500000000) (1269599461066150693447) := rfl
  have hInt14 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12624509512500000000 : Int) * 1269599461066150693447 = (12624509512500000000 : Int) * 1269599461066150693447 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G011082P01AtanMagnitude) = q11EdgeS000G011082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G011082P01AtanIndex_exact : atIdx q11EdgeS000G011082P01AtanReduced = q11EdgeS000G011082P01AtanIndex := by
  have hBridge1 : q11EdgeS000G011082P01AtanReduced = N3.frac (12624509512500000000) (1269599461066150693447) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1269599461066150693447 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1269599461066150693446 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12624509512500000000 : Int) * 8 < (1 : Int) * 1269599461066150693447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168603384966150693446 rfl
  have hBridge13 : q11EdgeS000G011082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G011082P01AtanIndex]
theorem q11EdgeS000G011082P01AtanRatio_exact : (q11EdgeS000G011082P01AtanReduced - (q11EdgeS000G011082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS000G011082P01AtanReduced * ((q11EdgeS000G011082P01AtanIndex : Rat) / 4)) = q11EdgeS000G011082P01AtanRatio := by
  have hBridge1 : q11EdgeS000G011082P01AtanReduced = N3.frac (12624509512500000000) (1269599461066150693447) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G011082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G011082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G011082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12624509512500000000 : Int) * 1 - (0 : Int) * 1269599461066150693447) * (1269599461066150693447 : Int) = (12624509512500000000 : Int) * 1269599461066150693447 * 1 := rfl
  have hBridge16 : (q11EdgeS000G011082P01AtanReduced - ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12624509512500000000) (1269599461066150693447) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12624509512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1269599461066150693447 * 1 := rfl
  have hBridge22 : (q11EdgeS000G011082P01AtanReduced * ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G011082P01AtanReduced * ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12624509512500000000 : Int) * 1 * (1269599461066150693447 : Int) = (12624509512500000000 : Int) * 1269599461066150693447 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P01AtanReduced - ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P01AtanReduced * ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12624509512500000000) (1269599461066150693447) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G011082P01AtanRatio = N3.frac (12624509512500000000) (1269599461066150693447) := rfl
  have hInt35 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1269599461066150693447 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12624509512500000000 : Int) * 1269599461066150693447 = (12624509512500000000 : Int) * 1269599461066150693447 := rfl
  have hBridge38 : ((q11EdgeS000G011082P01AtanReduced - ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G011082P01AtanReduced * ((q11EdgeS000G011082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G011082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G011082P01AtanDown_exact : rdn q11EdgeS000G011082P01AtanRatio = q11EdgeS000G011082P01AtanDown := by
  have hBridge1 : q11EdgeS000G011082P01AtanRatio = N3.frac (12624509512500000000) (1269599461066150693447) := rfl
  have hInt2 : 0 < (1269599461066150693447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10933208015 : Int) * 1269599461066150693447 ≤ (12624509512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394352012407451622295 rfl
  have hInt4 : (12624509512500000000 : Int) * 1099511627776 < ((10933208015 : Int)+1) * 1269599461066150693447 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875247448658699071151 rfl
  have hBridge5 : (rdn q11EdgeS000G011082P01AtanRatio) = N3.frac (10933208015) 1099511627776 := root129_rdn_cert (10933208015 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10933208015 : Int) * 1099511627776 = (10933208015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G011082P01AtanRatio) = q11EdgeS000G011082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G011082P01AtanUp_exact : rup q11EdgeS000G011082P01AtanRatio = q11EdgeS000G011082P01AtanUp := by
  have hBridge1 : q11EdgeS000G011082P01AtanRatio = N3.frac (12624509512500000000) (1269599461066150693447) := rfl
  have hInt2 : 0 < (1269599461066150693447 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10933208016 : Int)-1) * 1269599461066150693447 < (12624509512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394352012407451622294 rfl
  have hInt4 : (12624509512500000000 : Int) * 1099511627776 ≤ (10933208016 : Int) * 1269599461066150693447 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 875247448658699071152 rfl
  have hBridge5 : (rup q11EdgeS000G011082P01AtanRatio) = N3.frac (10933208016) 1099511627776 := root129_rup_cert (10933208016 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G011082P01AtanUp = N3.frac (683325501) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10933208016 : Int) * 68719476736 = (683325501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G011082P01AtanRatio) = q11EdgeS000G011082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G011082P01AtanH0 : Rat := ((1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G011082P01AtanH1 : Rat := ((493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G011082P01AtanH2 : Rat := ((1224338545718082499951691706201934147025441189069166056917897723840866305893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G011082P01AtanH3 : Rat := ((144677535803467803555303944822493609434880491964799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G011082P01AtanH4 : Rat := ((13297108200423427579605911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G011082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G011082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G011082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G011082P01AtanP1 : Rat := ((119535037499260240225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G011082P01AtanP2 : Rat := ((14288625189949551825109314119524708050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G011082P01AtanP3 : Rat := ((1707991347893494150367058892157171753444547352303028961390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G011082P01AtanP4 : Rat := ((204164809818860865974937385482076629788460783287103784439097877087140687562890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G011082P01AtanP5 : Rat := ((24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G011082P01AtanP6 : Rat := ((2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G011082P01AtanH6_exact : hsum (-q11EdgeS000G011082P01AtanDown ^ 2) 6 0 = q11EdgeS000G011082P01AtanH6 := by
  have hBridge1 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge8 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (-119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G011082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G011082P01AtanH5_exact : hsum (-q11EdgeS000G011082P01AtanDown ^ 2) 5 1 = q11EdgeS000G011082P01AtanH5 := by
  have hBridge1 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge8 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (-119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-119535037499260240225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH6)) = q11EdgeS000G011082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P01AtanDown ^ 2) 5 0 q11EdgeS000G011082P01AtanH6 q11EdgeS000G011082P01AtanH5 q11EdgeS000G011082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_72110fbecc4b0773 : q11EdgeS000G011082P01AtanH4 = N3.frac (13297108200423427579605911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanH4_exact : hsum (-q11EdgeS000G011082P01AtanDown ^ 2) 4 2 = q11EdgeS000G011082P01AtanH4 := by
  have hBridge1 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge8 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (-119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P01AtanH4 = N3.frac (13297108200423427579605911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72110fbecc4b0773
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-119535037499260240225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-119535037499260240225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH5) = N3.frac (-119535037499260240225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-119535037499260240225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297108200423427579605911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH5)) = N3.frac (13297108200423427579605911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297108200423427579605911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297108200423427579605911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH5)) = q11EdgeS000G011082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P01AtanDown ^ 2) 4 1 q11EdgeS000G011082P01AtanH5 q11EdgeS000G011082P01AtanH4 q11EdgeS000G011082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc6a3a12d153e6b4 : q11EdgeS000G011082P01AtanH3 = N3.frac (144677535803467803555303944822493609434880491964799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanH3_exact : hsum (-q11EdgeS000G011082P01AtanDown ^ 2) 3 3 = q11EdgeS000G011082P01AtanH3 := by
  have hBridge1 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge8 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (-119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P01AtanH3 = N3.frac (144677535803467803555303944822493609434880491964799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc6a3a12d153e6b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P01AtanH4 = N3.frac (13297108200423427579605911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_72110fbecc4b0773
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-119535037499260240225 : Int) * (13297108200423427579605911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1589470327369335265836230916915644436689969975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH4) = N3.frac (-1589470327369335265836230916915644436689969975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1589470327369335265836230916915644436689969975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144677535803467803555303944822493609434880491964799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH4)) = N3.frac (144677535803467803555303944822493609434880491964799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144677535803467803555303944822493609434880491964799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144677535803467803555303944822493609434880491964799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH4)) = q11EdgeS000G011082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P01AtanDown ^ 2) 3 2 q11EdgeS000G011082P01AtanH4 q11EdgeS000G011082P01AtanH3 q11EdgeS000G011082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7dad6771c79b46a : q11EdgeS000G011082P01AtanH2 = N3.frac (1224338545718082499951691706201934147025441189069166056917897723840866305893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanH2_exact : hsum (-q11EdgeS000G011082P01AtanDown ^ 2) 2 4 = q11EdgeS000G011082P01AtanH2 := by
  have hBridge1 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge8 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (-119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P01AtanH2 = N3.frac (1224338545718082499951691706201934147025441189069166056917897723840866305893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7dad6771c79b46a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P01AtanH3 = N3.frac (144677535803467803555303944822493609434880491964799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc6a3a12d153e6b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-119535037499260240225 : Int) * (144677535803467803555303944822493609434880491964799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-17294034667568089906692362581676888601030293127576212075074730983839775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH3) = N3.frac (-17294034667568089906692362581676888601030293127576212075074730983839775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-17294034667568089906692362581676888601030293127576212075074730983839775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224338545718082499951691706201934147025441189069166056917897723840866305893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH3)) = N3.frac (1224338545718082499951691706201934147025441189069166056917897723840866305893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224338545718082499951691706201934147025441189069166056917897723840866305893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224338545718082499951691706201934147025441189069166056917897723840866305893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH3)) = q11EdgeS000G011082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P01AtanDown ^ 2) 2 3 q11EdgeS000G011082P01AtanH3 q11EdgeS000G011082P01AtanH2 q11EdgeS000G011082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7dad80c660f0b248 : q11EdgeS000G011082P01AtanH1 = N3.frac (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanH1_exact : hsum (-q11EdgeS000G011082P01AtanDown ^ 2) 1 5 = q11EdgeS000G011082P01AtanH1 := by
  have hBridge1 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge8 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (-119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P01AtanH1 = N3.frac (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7dad80c660f0b248
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P01AtanH2 = N3.frac (1224338545718082499951691706201934147025441189069166056917897723840866305893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7dad6771c79b46a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-119535037499260240225 : Int) * (1224338545718082499951691706201934147025441189069166056917897723840866305893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-29270270794840147930542996073138295973953463416051799482821300019755875338748938918649502629185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH2) = N3.frac (-29270270794840147930542996073138295973953463416051799482821300019755875338748938918649502629185) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-29270270794840147930542996073138295973953463416051799482821300019755875338748938918649502629185 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH2)) = N3.frac (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH2)) = q11EdgeS000G011082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P01AtanDown ^ 2) 1 4 q11EdgeS000G011082P01AtanH2 q11EdgeS000G011082P01AtanH1 q11EdgeS000G011082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_09cb92a22c07973b : q11EdgeS000G011082P01AtanH0 = N3.frac (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanH0_exact : hsum (-q11EdgeS000G011082P01AtanDown ^ 2) 0 6 = q11EdgeS000G011082P01AtanH0 := by
  have hBridge1 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge8 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (-119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G011082P01AtanH0 = N3.frac (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09cb92a22c07973b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G011082P01AtanH1 = N3.frac (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7dad80c660f0b248
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-119535037499260240225 : Int) * (493383735026935388885319471129093400177250791200970738058283790106913000779989218116385592579719871 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-58976643267969799779671560838675005498424602843443599204782227943104394604017903249736251524980333189700147258666010975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH1) = N3.frac (-58976643267969799779671560838675005498424602843443599204782227943104394604017903249736251524980333189700147258666010975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-58976643267969799779671560838675005498424602843443599204782227943104394604017903249736251524980333189700147258666010975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH1)) = N3.frac (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G011082P01AtanDown ^ 2)) * q11EdgeS000G011082P01AtanH1)) = q11EdgeS000G011082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G011082P01AtanDown ^ 2) 0 5 q11EdgeS000G011082P01AtanH1 q11EdgeS000G011082P01AtanH0 q11EdgeS000G011082P01AtanH1_exact hBridge33
theorem q11EdgeS000G011082P01AtanP0_exact : (q11EdgeS000G011082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G011082P01AtanP0 := by
  have hBridge1 : q11EdgeS000G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G011082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ee77c769727b9980 : q11EdgeS000G011082P01AtanP1 = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanP1_exact : (q11EdgeS000G011082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G011082P01AtanP1 := by
  have hBridge1 : q11EdgeS000G011082P01AtanP1 = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee77c769727b9980
  have hBridge2 : q11EdgeS000G011082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge10 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (119535037499260240225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01AtanP0 * (q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119535037499260240225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (119535037499260240225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P01AtanP0 * (q11EdgeS000G011082P01AtanDown ^ 2)) = q11EdgeS000G011082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01AtanDown ^ 2) 0 q11EdgeS000G011082P01AtanP0 q11EdgeS000G011082P01AtanP1 q11EdgeS000G011082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bd22b327d69af0ee : q11EdgeS000G011082P01AtanP2 = N3.frac (14288625189949551825109314119524708050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanP2_exact : (q11EdgeS000G011082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G011082P01AtanP2 := by
  have hBridge1 : q11EdgeS000G011082P01AtanP2 = N3.frac (14288625189949551825109314119524708050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd22b327d69af0ee
  have hBridge2 : q11EdgeS000G011082P01AtanP1 = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ee77c769727b9980
  have hBridge3 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge10 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119535037499260240225 : Int) * (119535037499260240225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14288625189949551825109314119524708050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01AtanP1 * (q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (14288625189949551825109314119524708050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14288625189949551825109314119524708050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14288625189949551825109314119524708050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P01AtanP1 * (q11EdgeS000G011082P01AtanDown ^ 2)) = q11EdgeS000G011082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01AtanDown ^ 2) 1 q11EdgeS000G011082P01AtanP1 q11EdgeS000G011082P01AtanP2 q11EdgeS000G011082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_70ebb7b031bb6312 : q11EdgeS000G011082P01AtanP3 = N3.frac (1707991347893494150367058892157171753444547352303028961390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanP3_exact : (q11EdgeS000G011082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G011082P01AtanP3 := by
  have hBridge1 : q11EdgeS000G011082P01AtanP3 = N3.frac (1707991347893494150367058892157171753444547352303028961390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ebb7b031bb6312
  have hBridge2 : q11EdgeS000G011082P01AtanP2 = N3.frac (14288625189949551825109314119524708050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd22b327d69af0ee
  have hBridge3 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge10 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14288625189949551825109314119524708050625 : Int) * (119535037499260240225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1707991347893494150367058892157171753444547352303028961390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01AtanP2 * (q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (1707991347893494150367058892157171753444547352303028961390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1707991347893494150367058892157171753444547352303028961390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1707991347893494150367058892157171753444547352303028961390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P01AtanP2 * (q11EdgeS000G011082P01AtanDown ^ 2)) = q11EdgeS000G011082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01AtanDown ^ 2) 2 q11EdgeS000G011082P01AtanP2 q11EdgeS000G011082P01AtanP3 q11EdgeS000G011082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3bb4bf0bc53ce10e : q11EdgeS000G011082P01AtanP4 = N3.frac (204164809818860865974937385482076629788460783287103784439097877087140687562890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanP4_exact : (q11EdgeS000G011082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G011082P01AtanP4 := by
  have hBridge1 : q11EdgeS000G011082P01AtanP4 = N3.frac (204164809818860865974937385482076629788460783287103784439097877087140687562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bb4bf0bc53ce10e
  have hBridge2 : q11EdgeS000G011082P01AtanP3 = N3.frac (1707991347893494150367058892157171753444547352303028961390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_70ebb7b031bb6312
  have hBridge3 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge10 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1707991347893494150367058892157171753444547352303028961390625 : Int) * (119535037499260240225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (204164809818860865974937385482076629788460783287103784439097877087140687562890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01AtanP3 * (q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (204164809818860865974937385482076629788460783287103784439097877087140687562890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (204164809818860865974937385482076629788460783287103784439097877087140687562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (204164809818860865974937385482076629788460783287103784439097877087140687562890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P01AtanP3 * (q11EdgeS000G011082P01AtanDown ^ 2)) = q11EdgeS000G011082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01AtanDown ^ 2) 3 q11EdgeS000G011082P01AtanP3 q11EdgeS000G011082P01AtanP4 q11EdgeS000G011082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d7adc831cf6452d : q11EdgeS000G011082P01AtanP5 = N3.frac (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanP5_exact : (q11EdgeS000G011082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G011082P01AtanP5 := by
  have hBridge1 : q11EdgeS000G011082P01AtanP5 = N3.frac (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d7adc831cf6452d
  have hBridge2 : q11EdgeS000G011082P01AtanP4 = N3.frac (204164809818860865974937385482076629788460783287103784439097877087140687562890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3bb4bf0bc53ce10e
  have hBridge3 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge10 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (204164809818860865974937385482076629788460783287103784439097877087140687562890625 : Int) * (119535037499260240225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01AtanP4 * (q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P01AtanP4 * (q11EdgeS000G011082P01AtanDown ^ 2)) = q11EdgeS000G011082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01AtanDown ^ 2) 4 q11EdgeS000G011082P01AtanP4 q11EdgeS000G011082P01AtanP5 q11EdgeS000G011082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c2c006dfb85435dd : q11EdgeS000G011082P01AtanP6 = N3.frac (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanP6_exact : (q11EdgeS000G011082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G011082P01AtanP6 := by
  have hBridge1 : q11EdgeS000G011082P01AtanP6 = N3.frac (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2c006dfb85435dd
  have hBridge2 : q11EdgeS000G011082P01AtanP5 = N3.frac (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d7adc831cf6452d
  have hBridge3 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10933208015 : Int) * (10933208015 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (119535037499260240225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G011082P01AtanDown ^ 2) = (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanDown) := pow_two q11EdgeS000G011082P01AtanDown
  have hBridge10 : (q11EdgeS000G011082P01AtanDown ^ 2) = N3.frac (119535037499260240225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24404848197726868907822096128782060683713967523318254092678689547803437308848953617348568232900390625 : Int) * (119535037499260240225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G011082P01AtanP5 * (q11EdgeS000G011082P01AtanDown ^ 2)) = N3.frac (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G011082P01AtanP5 * (q11EdgeS000G011082P01AtanDown ^ 2)) = q11EdgeS000G011082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G011082P01AtanDown ^ 2) 5 q11EdgeS000G011082P01AtanP5 q11EdgeS000G011082P01AtanP6 q11EdgeS000G011082P01AtanP5_exact hBridge19
def q11EdgeS000G011082P01AtanSeries : QI := ⟨((307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Rat) / (9009 * 2 ^ 520)), ((307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G011082P01AtanShifted : QI := ⟨((307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Rat) / (9009 * 2 ^ 520)), ((307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G011082P01AtanPositive : QI := ⟨((4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G011082P01AtanValue : QI := ⟨((1716175978489 : Rat) / 1099511627776), ((1716175978491 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5f86f4613384b540 : q11EdgeS000G011082P01AtanSeries.lo = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_63f3697a49543b8a : q11EdgeS000G011082P01AtanSeries.hi = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanSeries_exact : atser q11EdgeS000G011082P01AtanRatio = q11EdgeS000G011082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G011082P01AtanRatio q11EdgeS000G011082P01AtanDown q11EdgeS000G011082P01AtanUp q11EdgeS000G011082P01AtanH0 q11EdgeS000G011082P01AtanP6 q11EdgeS000G011082P01AtanSeries
    q11EdgeS000G011082P01AtanDown_exact q11EdgeS000G011082P01AtanUp_exact q11EdgeS000G011082P01AtanH0_exact q11EdgeS000G011082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P01AtanDown = N3.frac (10933208015) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G011082P01AtanUp = N3.frac (683325501) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G011082P01AtanH0 = N3.frac (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_09cb92a22c07973b
  have hBridge7 : q11EdgeS000G011082P01AtanP6 = N3.frac (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c2c006dfb85435dd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10933208015 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10933208015 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G011082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (10933208015 : Int) * (1789440188870959682831772314637248553904987689827808450792442151854725697663066929975094493571610536851891198029855346898593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (19564321815327090205078190967047067707101170958901729324088661636081934113316310128285146867499498297967549714207966688002302379822895 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanH0) = N3.frac (19564321815327090205078190967047067707101170958901729324088661636081934113316310128285146867499498297967549714207966688002302379822895) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10933208015 : Int) * (2917234444479034964642438720027863483582768558938209036623468411646549104814980829957701046854101714191480896933837890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (31894731010012257574893952622954978062032946124473226928957133375313370019854223502164889196439155397223538187076425350491943359375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanP6) = N3.frac (31894731010012257574893952622954978062032946124473226928957133375313370019854223502164889196439155397223538187076425350491943359375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (31894731010012257574893952622954978062032946124473226928957133375313370019854223502164889196439155397223538187076425350491943359375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (31894731010012257574893952622954978062032946124473226928957133375313370019854223502164889196439155397223538187076425350491943359375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanP6) / (13 : Rat)) = N3.frac (31894731010012257574893952622954978062032946124473226928957133375313370019854223502164889196439155397223538187076425350491943359375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((19564321815327090205078190967047067707101170958901729324088661636081934113316310128285146867499498297967549714207966688002302379822895 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (31894731010012257574893952622954978062032946124473226928957133375313370019854223502164889196439155397223538187076425350491943359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanH0) - ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanP6) / (13 : Rat))) = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((19564321815327090205078190967047067707101170958901729324088661636081934113316310128285146867499498297967549714207966688002302379822895 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (31894731010012257574893952622954978062032946124473226928957133375313370019854223502164889196439155397223538187076425350491943359375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (307473579215382739251320230456238299188091118594730175173544065531241222344666841368783626233070826962744073419773126678637844911691161784482256262579803140635 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanH0) + ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanP6) / (13 : Rat))) = N3.frac (307473579215382739251320230456238299188091118594730175173544065531241222344666841368783626233070826962744073419773126678637844911691161784482256262579803140635) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((683325501 : Int) * 1099511627776 - (10933208015 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G011082P01AtanUp - q11EdgeS000G011082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((307473579215382739251320230456238299188091118594730175173544065531241222344666841368783626233070826962744073419773126678637844911691161784482256262579803140635 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanH0) + ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P01AtanUp - q11EdgeS000G011082P01AtanDown)) = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G011082P01AtanSeries.lo = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f86f4613384b540
  have hBridge52 : q11EdgeS000G011082P01AtanSeries.hi = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63f3697a49543b8a
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanH0) - ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanP6) / (13 : Rat))) = q11EdgeS000G011082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanH0) + ((q11EdgeS000G011082P01AtanDown * q11EdgeS000G011082P01AtanP6) / (13 : Rat))) + (q11EdgeS000G011082P01AtanUp - q11EdgeS000G011082P01AtanDown)) = q11EdgeS000G011082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_953c4537e86b91ee : q11EdgeS000G011082P01AtanShifted.lo = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2649eebfb7019b35 : q11EdgeS000G011082P01AtanShifted.hi = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanShifted_exact : atanS q11EdgeS000G011082P01AtanReduced = q11EdgeS000G011082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G011082P01AtanReduced q11EdgeS000G011082P01AtanRatio q11EdgeS000G011082P01AtanIndex q11EdgeS000G011082P01AtanSeries q11EdgeS000G011082P01AtanShifted
    q11EdgeS000G011082P01AtanIndex_exact q11EdgeS000G011082P01AtanRatio_exact q11EdgeS000G011082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P01AtanSeries.lo = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f86f4613384b540
  have hBridge5 : q11EdgeS000G011082P01AtanSeries.hi = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63f3697a49543b8a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G011082P01AtanSeries.lo) = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G011082P01AtanSeries.hi) = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G011082P01AtanShifted.lo = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_953c4537e86b91ee
  have hBridge17 : q11EdgeS000G011082P01AtanShifted.hi = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2649eebfb7019b35
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G011082P01AtanSeries.lo) = q11EdgeS000G011082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G011082P01AtanSeries.hi) = q11EdgeS000G011082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G011082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06544f1ec499e20d : q11EdgeS000G011082P01AtanPositive.lo = N3.frac (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e80095f3e08a05a : q11EdgeS000G011082P01AtanPositive.hi = N3.frac (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G011082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G011082P01AtanPositive_exact : atanP q11EdgeS000G011082P01AtanMagnitude = q11EdgeS000G011082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G011082P01AtanMagnitude q11EdgeS000G011082P01AtanReduced q11EdgeS000G011082P01AtanShifted q11EdgeS000G011082P01AtanPositive
    q11EdgeS000G011082P01AtanReduced_exact q11EdgeS000G011082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P01AtanMagnitude = N3.frac (1269599461066150693447) (12624509512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt7 : (1 : Int) * 12624509512500000000 < (1269599461066150693447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256974951553650693446 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G011082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G011082P01AtanShifted.lo = N3.frac (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_953c4537e86b91ee
  have hBridge24 : q11EdgeS000G011082P01AtanShifted.hi = N3.frac (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2649eebfb7019b35
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (307473579243506571941117004468755108631297753843219295840812790629331367393931815363810894704734664645243072587952007501110597177356252597376964424904171336219 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P01AtanShifted.hi) = N3.frac (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (307473579215382739251320186250141119311102119791711839757944471553577893824774317834196768048739979444790299419236700413968464359867234496556720480746307046885 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P01AtanShifted.lo) = N3.frac (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G011082P01AtanPositive.lo = N3.frac (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06544f1ec499e20d
  have hBridge46 : q11EdgeS000G011082P01AtanPositive.hi = N3.frac (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e80095f3e08a05a
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G011082P01AtanShifted.hi) = q11EdgeS000G011082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G011082P01AtanShifted.lo) = q11EdgeS000G011082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G011082P01AtanValue_exact : atanI q11EdgeS000G011082P01AtanArgument = q11EdgeS000G011082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G011082P01AtanArgument q11EdgeS000G011082P01AtanMagnitude q11EdgeS000G011082P01AtanPositive q11EdgeS000G011082P01AtanValue
    q11EdgeS000G011082P01AtanMagnitude_exact q11EdgeS000G011082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P01AtanArgument = N3.frac (1269599461066150693447) (12624509512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12624509512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12624509512499999999 rfl
  have hInt7 : (0 : Int) * 12624509512500000000 ≤ (1269599461066150693447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269599461066150693447 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G011082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G011082P01AtanPositive.lo = N3.frac (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06544f1ec499e20d
  have hBridge10 : q11EdgeS000G011082P01AtanPositive.hi = N3.frac (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e80095f3e08a05a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716175978489 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 836557944537682504939573055013971373709219181547592746694888557144884926275500752124194176332604502442496237639986660647279708623747680568301291999349848000112748749737951232 rfl
  have hInt13 : (4602951630142295979094081315936700915919797528339361987007776803142242531083948481064570644924734067373251362457952270998715440986867125582677986639746867752473705900774905557 : Int) * 1099511627776 < ((1716175978489 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2112439654115951705755309542858012702522753637732604322150608636372922010905470554370143849843802552734737576090532207324924117798440470033442378505918990399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G011082P01AtanPositive.lo) = N3.frac (1716175978489) 1099511627776 := root129_rdn_cert (1716175978489 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716175978491 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 836557960749972890300691188779389580893798815845209267679905572794249983519813598581258142512889171525125701155637692357168244276121648923064550358660933305878453218101428223 rfl
  have hInt17 : (4602951630144978076800342876712353386186700022273880623217152105993273936499697487411189347146038807671940548809300472493086691996884868285730633650443420257928980344609843499 : Int) * 1099511627776 ≤ (1716175978491 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2112439637903661320394191409092594495338174003434987801165591620723556953661157707913079883663517883652108112574881175615035582146066501678679120146607905094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G011082P01AtanPositive.hi) = N3.frac (1716175978491) 1099511627776 := root129_rup_cert (1716175978491 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G011082P01AtanValue.lo = N3.frac (1716175978489) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G011082P01AtanValue.hi = N3.frac (1716175978491) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716175978489 : Int) * 1099511627776 = (1716175978489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G011082P01AtanPositive.lo) = q11EdgeS000G011082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716175978491 : Int) * 1099511627776 = (1716175978491 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G011082P01AtanPositive.hi) = q11EdgeS000G011082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G011082P01 : EV := ⟨⟨((-615958061915 : Rat) / 1099511627776), ((-615958061913 : Rat) / 1099511627776)⟩, ⟨((1558396611693 : Rat) / 2199023255552), ((779198305847 : Rat) / 1099511627776)⟩, ⟨((1716175978489 : Rat) / 1099511627776), ((1716175978491 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G011082P01AtU_exact : edge q11EdgeS000G011082P01U q11EdgeS000G011082Y = q11EdgeS000G011082P01 := by
  refine q11Edge082_exact q11EdgeS000G011082P01U q11EdgeS000G011082Y q11EdgeS000G011082P01LogArgument q11EdgeS000G011082P01AtanArgument q11EdgeS000G011082P01LogValue q11EdgeS000G011082P01AtanValue q11EdgeS000G011082P01
    q11EdgeS000G011082P01LogArgument_exact q11EdgeS000G011082P01AtanArgument_exact q11EdgeS000G011082P01LogValue_exact q11EdgeS000G011082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G011082P01U = N3.frac (1269599461066150693447) (625048627063688702500) := rfl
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
  have hInt17 : 0 < (625048627063688702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625048627063688702499 rfl
  have hInt18 : (0 : Int) * 625048627063688702500 ≤ (1269599461066150693447 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1269599461066150693447 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G011082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250019450825475481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250019450825475480 rfl
  have hInt22 : (0 : Int) * 250019450825475481 ≤ (5049803805000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5049803805000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G011082P01LogValue.lo = N3.frac (1558396611693) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G011082P01LogValue.hi = N3.frac (779198305847) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1558396611693 : Int) * (2199023255552 : Int) = (1558396611693 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.lo) = N3.frac (1558396611693) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (779198305847 : Int) * (1099511627776 : Int) = (779198305847 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.hi) = N3.frac (779198305847) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G011082P01AtanValue.lo = N3.frac (1716175978489) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G011082P01AtanValue.hi = N3.frac (1716175978491) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1558396611693 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-640626643859 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.lo) - (1 : Rat)) = N3.frac (-640626643859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1269599461066150693447 : Int) * (-640626643859 : Int) * (1374496466763900665017432801280000 : Int) = (-813339241788003256730897154091973 : Int) * 625048627063688702500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.lo) - (1 : Rat))) = N3.frac (-813339241788003256730897154091973) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5049803805000000 : Int) * (1716175978489 : Int) * (4295301458637189578179477504 : Int) = (135411749784739849228828125 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.lo) = N3.frac (135411749784739849228828125) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1374496466763900665017432801280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-813339241788003256730897154091973 : Int) * 4295301458637189578179477504 + (135411749784739849228828125 : Int) * 1374496466763900665017432801280000) * (1374496466763900665017432801280000 : Int) = (-770007481856886504977672154091973 : Int) * 1374496466763900665017432801280000 * 4295301458637189578179477504 := rfl
  have hBridge57 : ((q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.lo)) = N3.frac (-770007481856886504977672154091973) (1374496466763900665017432801280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((779198305847 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-320313321929 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.hi) - (1 : Rat)) = N3.frac (-320313321929) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625048627063688702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1269599461066150693447 : Int) * (-320313321929 : Int) * (687248233381950332508716400640000 : Int) = (-406669620893366828634915501699263 : Int) * 625048627063688702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.hi) - (1 : Rat))) = N3.frac (-406669620893366828634915501699263) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250019450825475481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5049803805000000 : Int) * (1716175978491 : Int) * (4295301458637189578179477504 : Int) = (135411749784897655597734375 : Int) * 250019450825475481 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.hi) = N3.frac (135411749784897655597734375) (4295301458637189578179477504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295301458637189578179477504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687248233381950332508716400640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-406669620893366828634915501699263 : Int) * 4295301458637189578179477504 + (135411749784897655597734375 : Int) * 687248233381950332508716400640000) * (687248233381950332508716400640000 : Int) = (-385003740927783203739278001699263 : Int) * 687248233381950332508716400640000 * 4295301458637189578179477504 := rfl
  have hBridge77 : ((q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.hi)) = N3.frac (-385003740927783203739278001699263) (687248233381950332508716400640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1374496466763900665017432801280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-615958061915 : Int) * 1374496466763900665017432801280000 ≤ (-770007481856886504977672154091973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 743397346429711284244598805757952 rfl
  have hInt80 : (-770007481856886504977672154091973 : Int) * 1099511627776 < ((-615958061915 : Int)+1) * 1374496466763900665017432801280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631099120334189380772833995522047 rfl
  have hBridge81 : (rdn ((q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.lo))) = N3.frac (-615958061915) 1099511627776 := root129_rdn_cert (-615958061915 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687248233381950332508716400640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-615958061913 : Int)-1) * 687248233381950332508716400640000 < (-385003740927783203739278001699263 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410181714871018094735194075430911 rfl
  have hInt84 : (-385003740927783203739278001699263 : Int) * 1099511627776 ≤ (-615958061913 : Int) * 687248233381950332508716400640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277066518510932237773522325209088 rfl
  have hBridge85 : (rup ((q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.hi))) = N3.frac (-615958061913) 1099511627776 := root129_rup_cert (-615958061913 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G011082P01.g.lo = N3.frac (-615958061915) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-615958061915 : Int) * 1099511627776 = (-615958061915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.lo))) = q11EdgeS000G011082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G011082P01.g.hi = N3.frac (-615958061913) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-615958061913 : Int) * 1099511627776 = (-615958061913 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G011082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS000G011082Y * q11EdgeS000G011082P01AtanValue.hi))) = q11EdgeS000G011082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G011082P01.l.lo = N3.frac (1558396611693) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1558396611693 : Int) * 2199023255552 = (1558396611693 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.lo) = q11EdgeS000G011082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G011082P01.l.hi = N3.frac (779198305847) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (779198305847 : Int) * 1099511627776 = (779198305847 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G011082P01LogValue.hi) = q11EdgeS000G011082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G011082P01.a.lo = N3.frac (1716175978489) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716175978489 : Int) * 1099511627776 = (1716175978489 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G011082P01AtanValue.lo = q11EdgeS000G011082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G011082P01.a.hi = N3.frac (1716175978491) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716175978491 : Int) * 1099511627776 = (1716175978491 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G011082P01AtanValue.hi = q11EdgeS000G011082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G011082P01_exact : edge (q11EdgeS000G011082X - pinnedEdge 1) q11EdgeS000G011082Y = q11EdgeS000G011082P01 := by
  rw [q11EdgeS000G011082P01U_exact]
  exact q11EdgeS000G011082P01AtU_exact

end Li2Lean.P0.Q11Data
end
