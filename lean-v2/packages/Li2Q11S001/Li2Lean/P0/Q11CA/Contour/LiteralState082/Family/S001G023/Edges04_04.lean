/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082P04U : Rat := ((516956650710779334619 : Rat) / 313242445333504405000)
def q11EdgeS001G023082P04LogArgument : Rat := ((268460884205803723639348045221428371875161 : Rat) / 98120829558513495592165638154404025000000)
def q11EdgeS001G023082P04AtanArgument : Rat := ((516956650710779334619 : Rat) / 34881305762500000000)
theorem q11EdgeS001G023082P04U_exact : q11EdgeS001G023082X - pinnedEdge 4 = q11EdgeS001G023082P04U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (24 : Int) * 313242445333504405000) * (313242445333504405000 : Int) = (516956650710779334619 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 4) = N3.frac (516956650710779334619) (313242445333504405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P04U = N3.frac (516956650710779334619) (313242445333504405000) := rfl
  have hInt9 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (516956650710779334619 : Int) * 313242445333504405000 = (516956650710779334619 : Int) * 313242445333504405000 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 4) = q11EdgeS001G023082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P04LogArgument_exact : q11EdgeS001G023082P04U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P04LogArgument := by
  have hBridge1 : q11EdgeS001G023082P04U = N3.frac (516956650710779334619) (313242445333504405000) := rfl
  have hInt2 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (516956650710779334619 : Int) * (516956650710779334619 : Int) * (98120829558513495592165638154404025000000 : Int) = (267244178714106707932941795221428371875161 : Int) * 313242445333504405000 * 313242445333504405000 := rfl
  have hBridge6 : (q11EdgeS001G023082P04U * q11EdgeS001G023082P04U) = N3.frac (267244178714106707932941795221428371875161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04U ^ 2) = (q11EdgeS001G023082P04U * q11EdgeS001G023082P04U) := pow_two q11EdgeS001G023082P04U
  have hBridge8 : (q11EdgeS001G023082P04U ^ 2) = N3.frac (267244178714106707932941795221428371875161) (98120829558513495592165638154404025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((267244178714106707932941795221428371875161 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 98120829558513495592165638154404025000000) * (98120829558513495592165638154404025000000 : Int) = (268460884205803723639348045221428371875161 : Int) * 98120829558513495592165638154404025000000 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P04U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (268460884205803723639348045221428371875161) (98120829558513495592165638154404025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P04LogArgument = N3.frac (268460884205803723639348045221428371875161) (98120829558513495592165638154404025000000) := rfl
  have hInt23 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268460884205803723639348045221428371875161 : Int) * 98120829558513495592165638154404025000000 = (268460884205803723639348045221428371875161 : Int) * 98120829558513495592165638154404025000000 := rfl
  have hBridge26 : ((q11EdgeS001G023082P04U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P04AtanArgument_exact : q11EdgeS001G023082P04U / q11EdgeS001G023082Y = q11EdgeS001G023082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P04U = N3.frac (516956650710779334619) (313242445333504405000) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (516956650710779334619 : Int) * 62648489066700881 * (34881305762500000000 : Int) = (516956650710779334619 : Int) * 313242445333504405000 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P04U / q11EdgeS001G023082Y) = N3.frac (516956650710779334619) (34881305762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P04AtanArgument = N3.frac (516956650710779334619) (34881305762500000000) := rfl
  have hInt10 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (516956650710779334619 : Int) * 34881305762500000000 = (516956650710779334619 : Int) * 34881305762500000000 := rfl
  have hBridge13 : (q11EdgeS001G023082P04U / q11EdgeS001G023082Y) = q11EdgeS001G023082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P04LogK : Int := 2
def q11EdgeS001G023082P04LogDown : Rat := ((752072381357 : Rat) / 1099511627776)
def q11EdgeS001G023082P04LogUp : Rat := ((376036190679 : Rat) / 549755813888)
def q11EdgeS001G023082P04LogY : Rat := ((-347439246419 : Rat) / 1851584009133)
theorem q11EdgeS001G023082P04LogK_exact : logRed q11EdgeS001G023082P04LogArgument = q11EdgeS001G023082P04LogK := by
  have hBridge1 : q11EdgeS001G023082P04LogArgument = N3.frac (268460884205803723639348045221428371875161) (98120829558513495592165638154404025000000) := rfl
  have hInt2 : (98120829558513495592165638154404025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7161370699384659474912426073902652814441 : Int) * 268460884205803723639348045221428371875161 + (-19593677700572701754445276806081003917974 : Int) * 98120829558513495592165638154404025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P04LogArgument.num = (268460884205803723639348045221428371875161 : Int) ∧ q11EdgeS001G023082P04LogArgument.den = (98120829558513495592165638154404025000000 : Nat) := N3.canonical hInt2 (7161370699384659474912426073902652814441) (-19593677700572701754445276806081003917974) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 268460884205803723639348045221428371875161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (268460884205803723639348045221428371875161 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 268460884205803723639348045221428371875161 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98120829558513495592165638154404025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98120829558513495592165638154404025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98120829558513495592165638154404025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196241659117026991184331276308808050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268460884205803723639348045221428371875161 : Int) * 1 * (196241659117026991184331276308808050000000 : Int) = (268460884205803723639348045221428371875161 : Int) * 98120829558513495592165638154404025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P04LogArgument / pow2z (1 : Int)) = N3.frac (268460884205803723639348045221428371875161) (196241659117026991184331276308808050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196241659117026991184331276308808050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196241659117026991184331276308808049999999 rfl
  have hInt41 : (4 : Int) * 196241659117026991184331276308808050000000 < (268460884205803723639348045221428371875161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20416016149303206180719030429052915625482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 268460884205803723639348045221428371875161 : Int) - (Nat.log2 98120829558513495592165638154404025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G023082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G023082P04LogDown_exact : rdn (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK) = q11EdgeS001G023082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogArgument = N3.frac (268460884205803723639348045221428371875161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268460884205803723639348045221428371875161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (268460884205803723639348045221428371875161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK) = N3.frac (268460884205803723639348045221428371875161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392483318234053982368662552617616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (752072381357 : Int) * 392483318234053982368662552617616100000000 ≤ (268460884205803723639348045221428371875161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125262752972282526535513360824680872071936 rfl
  have hInt18 : (268460884205803723639348045221428371875161 : Int) * 1099511627776 < ((752072381357 : Int)+1) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267220565261771455833149191792935227928063 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK)) = N3.frac (752072381357) 1099511627776 := root129_rdn_cert (752072381357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P04LogDown = N3.frac (752072381357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752072381357 : Int) * 1099511627776 = (752072381357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK)) = q11EdgeS001G023082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P04LogUp_exact : rup (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK) = q11EdgeS001G023082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G023082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogArgument = N3.frac (268460884205803723639348045221428371875161) (98120829558513495592165638154404025000000) := rfl
  have hInt10 : (98120829558513495592165638154404025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (392483318234053982368662552617616100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (268460884205803723639348045221428371875161 : Int) * 1 * (392483318234053982368662552617616100000000 : Int) = (268460884205803723639348045221428371875161 : Int) * 98120829558513495592165638154404025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK) = N3.frac (268460884205803723639348045221428371875161) (392483318234053982368662552617616100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (392483318234053982368662552617616100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((752072381358 : Int)-1) * 392483318234053982368662552617616100000000 < (268460884205803723639348045221428371875161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125262752972282526535513360824680872071935 rfl
  have hInt18 : (268460884205803723639348045221428371875161 : Int) * 1099511627776 ≤ (752072381358 : Int) * 392483318234053982368662552617616100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267220565261771455833149191792935227928064 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK)) = N3.frac (752072381358) 1099511627776 := root129_rup_cert (752072381358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P04LogUp = N3.frac (376036190679) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (752072381358 : Int) * 549755813888 = (376036190679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P04LogArgument / pow2z q11EdgeS001G023082P04LogK)) = q11EdgeS001G023082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P04LogY_exact : logCoordinate q11EdgeS001G023082P04LogDown = q11EdgeS001G023082P04LogY := by
  have hBridge1 : q11EdgeS001G023082P04LogDown = N3.frac (752072381357) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((752072381357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347439246419 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P04LogDown - (1 : Rat)) = N3.frac (-347439246419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((752072381357 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1851584009133 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P04LogDown + (1 : Rat)) = N3.frac (1851584009133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-347439246419 : Int) * 1099511627776 * (1851584009133 : Int) = (-347439246419 : Int) * 1099511627776 * (1851584009133 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P04LogDown - (1 : Rat)) / (q11EdgeS001G023082P04LogDown + (1 : Rat))) = N3.frac (-347439246419) (1851584009133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P04LogDown = ((q11EdgeS001G023082P04LogDown - (1 : Rat)) / (q11EdgeS001G023082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P04LogDown = N3.frac (-347439246419) (1851584009133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt23 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-347439246419 : Int) * 1851584009133 = (-347439246419 : Int) * 1851584009133 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P04LogDown = q11EdgeS001G023082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P04LogH0 : Rat := ((20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812 : Rat) / 20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985)
def q11EdgeS001G023082P04LogH1 : Rat := ((2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907 : Rat) / 5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865)
def q11EdgeS001G023082P04LogH2 : Rat := ((353668490975285074421012576584839116757722402348840903091885092852960616032 : Rat) / 1723767739571265568165586565853603307431987433551097391553118055313548796785)
def q11EdgeS001G023082P04LogH3 : Rat := ((14770351158952911075899581246101108004512042514735 : Rat) / 100559221247810003903693637138969035287043758346613)
def q11EdgeS001G023082P04LogH4 : Rat := ((478992877052064088153588 : Rat) / 4190221863516374189058731)
def q11EdgeS001G023082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P04LogP1 : Rat := ((120714029952202604323561 : Rat) / 3428363342877033427411689)
def q11EdgeS001G023082P04LogP2 : Rat := ((14571877027301267491069535555110069610379720721 : Rat) / 11753675210782987469262892652606770358225893832721)
def q11EdgeS001G023082P04LogP3 : Rat := ((1759029999933458250932662256343671952463740091498499641533030300207481 : Rat) / 40295869236730883411663062578395921472436069875220458503839123370966075769)
def q11EdgeS001G023082P04LogP4 : Rat := ((212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841 : Rat) / 138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841)
def q11EdgeS001G023082P04LogP5 : Rat := ((25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801 : Rat) / 473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449)
def q11EdgeS001G023082P04LogP6 : Rat := ((3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361 : Rat) / 1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361)
theorem q11EdgeS001G023082P04LogH6_exact : hsum (q11EdgeS001G023082P04LogY ^ 2) 6 0 = q11EdgeS001G023082P04LogH6 := by
  have hBridge1 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt2 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge6 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge8 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P04LogH5_exact : hsum (q11EdgeS001G023082P04LogY ^ 2) 5 1 = q11EdgeS001G023082P04LogH5 := by
  have hBridge1 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt2 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge6 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge8 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120714029952202604323561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3428363342877033427411689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH6)) = q11EdgeS001G023082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 5 0 q11EdgeS001G023082P04LogH6 q11EdgeS001G023082P04LogH5 q11EdgeS001G023082P04LogH6_exact hBridge32
theorem q11EdgeS001G023082P04LogH4_exact : hsum (q11EdgeS001G023082P04LogY ^ 2) 4 2 = q11EdgeS001G023082P04LogH4 := by
  have hBridge1 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt2 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge6 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge8 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogH4 = N3.frac (478992877052064088153588) (4190221863516374189058731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37711996771647367701528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120714029952202604323561 : Int) * (1 : Int) * (37711996771647367701528579 : Int) = (120714029952202604323561 : Int) * 3428363342877033427411689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH5) = N3.frac (120714029952202604323561) (37711996771647367701528579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37711996771647367701528579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4190221863516374189058731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37711996771647367701528579 + (120714029952202604323561 : Int) * 9) * (4190221863516374189058731 : Int) = (478992877052064088153588 : Int) * 9 * 37711996771647367701528579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH5)) = N3.frac (478992877052064088153588) (4190221863516374189058731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4190221863516374189058731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4190221863516374189058731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (478992877052064088153588 : Int) * 4190221863516374189058731 = (478992877052064088153588 : Int) * 4190221863516374189058731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH5)) = q11EdgeS001G023082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 4 1 q11EdgeS001G023082P04LogH5 q11EdgeS001G023082P04LogH4 q11EdgeS001G023082P04LogH5_exact hBridge32
theorem q11EdgeS001G023082P04LogH3_exact : hsum (q11EdgeS001G023082P04LogY ^ 2) 3 3 = q11EdgeS001G023082P04LogH3 := by
  have hBridge1 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt2 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge6 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge8 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogH3 = N3.frac (14770351158952911075899581246101108004512042514735) (100559221247810003903693637138969035287043758346613) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P04LogH4 = N3.frac (478992877052064088153588) (4190221863516374189058731) := rfl
  have hInt19 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4190221863516374189058731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14365603035401429129099091019852719326720536906659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120714029952202604323561 : Int) * (478992877052064088153588 : Int) * (14365603035401429129099091019852719326720536906659 : Int) = (57821160507354563828641460892626953970215086868 : Int) * 3428363342877033427411689 * 4190221863516374189058731 := rfl
  have hBridge23 : ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH4) = N3.frac (57821160507354563828641460892626953970215086868) (14365603035401429129099091019852719326720536906659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14365603035401429129099091019852719326720536906659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100559221247810003903693637138969035287043758346613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14365603035401429129099091019852719326720536906659 + (57821160507354563828641460892626953970215086868 : Int) * 7) * (100559221247810003903693637138969035287043758346613 : Int) = (14770351158952911075899581246101108004512042514735 : Int) * 7 * 14365603035401429129099091019852719326720536906659 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH4)) = N3.frac (14770351158952911075899581246101108004512042514735) (100559221247810003903693637138969035287043758346613) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100559221247810003903693637138969035287043758346613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100559221247810003903693637138969035287043758346613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14770351158952911075899581246101108004512042514735 : Int) * 100559221247810003903693637138969035287043758346613 = (14770351158952911075899581246101108004512042514735 : Int) * 100559221247810003903693637138969035287043758346613 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH4)) = q11EdgeS001G023082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 3 2 q11EdgeS001G023082P04LogH4 q11EdgeS001G023082P04LogH3 q11EdgeS001G023082P04LogH4_exact hBridge32
theorem q11EdgeS001G023082P04LogH2_exact : hsum (q11EdgeS001G023082P04LogY ^ 2) 2 4 = q11EdgeS001G023082P04LogH2 := by
  have hBridge1 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt2 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge6 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge8 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogH2 = N3.frac (353668490975285074421012576584839116757722402348840903091885092852960616032) (1723767739571265568165586565853603307431987433551097391553118055313548796785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P04LogH3 = N3.frac (14770351158952911075899581246101108004512042514735) (100559221247810003903693637138969035287043758346613) := rfl
  have hInt19 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100559221247810003903693637138969035287043758346613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (344753547914253113633117313170720661486397486710219478310623611062709759357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120714029952202604323561 : Int) * (14770351158952911075899581246101108004512042514735 : Int) * (344753547914253113633117313170720661486397486710219478310623611062709759357 : Int) = (1782988612206392157579052682823691054264983127724284956252296358050171335 : Int) * 3428363342877033427411689 * 100559221247810003903693637138969035287043758346613 := rfl
  have hBridge23 : ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH3) = N3.frac (1782988612206392157579052682823691054264983127724284956252296358050171335) (344753547914253113633117313170720661486397486710219478310623611062709759357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (344753547914253113633117313170720661486397486710219478310623611062709759357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1723767739571265568165586565853603307431987433551097391553118055313548796785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 344753547914253113633117313170720661486397486710219478310623611062709759357 + (1782988612206392157579052682823691054264983127724284956252296358050171335 : Int) * 5) * (1723767739571265568165586565853603307431987433551097391553118055313548796785 : Int) = (353668490975285074421012576584839116757722402348840903091885092852960616032 : Int) * 5 * 344753547914253113633117313170720661486397486710219478310623611062709759357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH3)) = N3.frac (353668490975285074421012576584839116757722402348840903091885092852960616032) (1723767739571265568165586565853603307431987433551097391553118055313548796785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1723767739571265568165586565853603307431987433551097391553118055313548796785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1723767739571265568165586565853603307431987433551097391553118055313548796785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353668490975285074421012576584839116757722402348840903091885092852960616032 : Int) * 1723767739571265568165586565853603307431987433551097391553118055313548796785 = (353668490975285074421012576584839116757722402348840903091885092852960616032 : Int) * 1723767739571265568165586565853603307431987433551097391553118055313548796785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH3)) = q11EdgeS001G023082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 2 3 q11EdgeS001G023082P04LogH3 q11EdgeS001G023082P04LogH2 q11EdgeS001G023082P04LogH3_exact hBridge32
theorem q11EdgeS001G023082P04LogH1_exact : hsum (q11EdgeS001G023082P04LogY ^ 2) 1 5 = q11EdgeS001G023082P04LogH1 := by
  have hBridge1 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt2 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge6 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge8 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogH1 = N3.frac (2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907) (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P04LogH2 = N3.frac (353668490975285074421012576584839116757722402348840903091885092852960616032) (1723767739571265568165586565853603307431987433551097391553118055313548796785) := rfl
  have hInt19 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1723767739571265568165586565853603307431987433551097391553118055313548796785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120714029952202604323561 : Int) * (353668490975285074421012576584839116757722402348840903091885092852960616032 : Int) * (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) = (42692748812740858930775548493703171806196572241218086975167449295517928668229033151711337211929952 : Int) * 3428363342877033427411689 * 1723767739571265568165586565853603307431987433551097391553118055313548796785 := rfl
  have hBridge23 : ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH2) = N3.frac (42692748812740858930775548493703171806196572241218086975167449295517928668229033151711337211929952) (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 + (42692748812740858930775548493703171806196572241218086975167449295517928668229033151711337211929952 : Int) * 3) * (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) = (2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907 : Int) * 3 * 5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH2)) = N3.frac (2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907) (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907 : Int) * 5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 = (2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907 : Int) * 5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH2)) = q11EdgeS001G023082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 1 4 q11EdgeS001G023082P04LogH2 q11EdgeS001G023082P04LogH1 q11EdgeS001G023082P04LogH2_exact hBridge32
theorem q11EdgeS001G023082P04LogH0_exact : hsum (q11EdgeS001G023082P04LogY ^ 2) 0 6 = q11EdgeS001G023082P04LogH0 := by
  have hBridge1 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt2 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge6 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge8 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P04LogH0 = N3.frac (20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812) (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P04LogH1 = N3.frac (2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907) (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865) := rfl
  have hInt19 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120714029952202604323561 : Int) * (2012593458806118058645304194230997757678880216280070680766551311325887503816305811591729578143469907 : Int) * (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) = (242948267067928773628482049914472027311594431885125327498405874415140036870050033002214398536454606390690448074717094578827 : Int) * 3428363342877033427411689 * 5909702129980131599143585937211883757618050932116557781374151586091108725444230335320054722794619865 := rfl
  have hBridge23 : ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH1) = N3.frac (242948267067928773628482049914472027311594431885125327498405874415140036870050033002214398536454606390690448074717094578827) (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 + (242948267067928773628482049914472027311594431885125327498405874415140036870050033002214398536454606390690448074717094578827 : Int) * 1) * (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) = (20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812 : Int) * 1 * 20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH1)) = N3.frac (20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812) (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812 : Int) * 20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 = (20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812 : Int) * 20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P04LogY ^ 2) * q11EdgeS001G023082P04LogH1)) = q11EdgeS001G023082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 0 5 q11EdgeS001G023082P04LogH1 q11EdgeS001G023082P04LogH0 q11EdgeS001G023082P04LogH1_exact hBridge32
theorem q11EdgeS001G023082P04LogP0_exact : (q11EdgeS001G023082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P04LogP0 := by
  have hBridge1 : q11EdgeS001G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P04LogP1_exact : (q11EdgeS001G023082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P04LogP1 := by
  have hBridge1 : q11EdgeS001G023082P04LogP1 = N3.frac (120714029952202604323561) (3428363342877033427411689) := rfl
  have hBridge2 : q11EdgeS001G023082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt4 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge8 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge10 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120714029952202604323561 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1 * 3428363342877033427411689 := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogP0 * (q11EdgeS001G023082P04LogY ^ 2)) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120714029952202604323561 : Int) * 3428363342877033427411689 = (120714029952202604323561 : Int) * 3428363342877033427411689 := rfl
  have hBridge19 : (q11EdgeS001G023082P04LogP0 * (q11EdgeS001G023082P04LogY ^ 2)) = q11EdgeS001G023082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 0 q11EdgeS001G023082P04LogP0 q11EdgeS001G023082P04LogP1 q11EdgeS001G023082P04LogP0_exact hBridge19
theorem q11EdgeS001G023082P04LogP2_exact : (q11EdgeS001G023082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P04LogP2 := by
  have hBridge1 : q11EdgeS001G023082P04LogP2 = N3.frac (14571877027301267491069535555110069610379720721) (11753675210782987469262892652606770358225893832721) := rfl
  have hBridge2 : q11EdgeS001G023082P04LogP1 = N3.frac (120714029952202604323561) (3428363342877033427411689) := rfl
  have hBridge3 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt4 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge8 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge10 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge9.trans hBridge8
  have hInt11 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11753675210782987469262892652606770358225893832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120714029952202604323561 : Int) * (120714029952202604323561 : Int) * (11753675210782987469262892652606770358225893832721 : Int) = (14571877027301267491069535555110069610379720721 : Int) * 3428363342877033427411689 * 3428363342877033427411689 := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogP1 * (q11EdgeS001G023082P04LogY ^ 2)) = N3.frac (14571877027301267491069535555110069610379720721) (11753675210782987469262892652606770358225893832721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11753675210782987469262892652606770358225893832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11753675210782987469262892652606770358225893832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14571877027301267491069535555110069610379720721 : Int) * 11753675210782987469262892652606770358225893832721 = (14571877027301267491069535555110069610379720721 : Int) * 11753675210782987469262892652606770358225893832721 := rfl
  have hBridge19 : (q11EdgeS001G023082P04LogP1 * (q11EdgeS001G023082P04LogY ^ 2)) = q11EdgeS001G023082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 1 q11EdgeS001G023082P04LogP1 q11EdgeS001G023082P04LogP2 q11EdgeS001G023082P04LogP1_exact hBridge19
theorem q11EdgeS001G023082P04LogP3_exact : (q11EdgeS001G023082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P04LogP3 := by
  have hBridge1 : q11EdgeS001G023082P04LogP3 = N3.frac (1759029999933458250932662256343671952463740091498499641533030300207481) (40295869236730883411663062578395921472436069875220458503839123370966075769) := rfl
  have hBridge2 : q11EdgeS001G023082P04LogP2 = N3.frac (14571877027301267491069535555110069610379720721) (11753675210782987469262892652606770358225893832721) := rfl
  have hBridge3 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt4 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge8 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge10 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge9.trans hBridge8
  have hInt11 : (11753675210782987469262892652606770358225893832721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40295869236730883411663062578395921472436069875220458503839123370966075769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14571877027301267491069535555110069610379720721 : Int) * (120714029952202604323561 : Int) * (40295869236730883411663062578395921472436069875220458503839123370966075769 : Int) = (1759029999933458250932662256343671952463740091498499641533030300207481 : Int) * 11753675210782987469262892652606770358225893832721 * 3428363342877033427411689 := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogP2 * (q11EdgeS001G023082P04LogY ^ 2)) = N3.frac (1759029999933458250932662256343671952463740091498499641533030300207481) (40295869236730883411663062578395921472436069875220458503839123370966075769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40295869236730883411663062578395921472436069875220458503839123370966075769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40295869236730883411663062578395921472436069875220458503839123370966075769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1759029999933458250932662256343671952463740091498499641533030300207481 : Int) * 40295869236730883411663062578395921472436069875220458503839123370966075769 = (1759029999933458250932662256343671952463740091498499641533030300207481 : Int) * 40295869236730883411663062578395921472436069875220458503839123370966075769 := rfl
  have hBridge19 : (q11EdgeS001G023082P04LogP2 * (q11EdgeS001G023082P04LogY ^ 2)) = q11EdgeS001G023082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 2 q11EdgeS001G023082P04LogP2 q11EdgeS001G023082P04LogP3 q11EdgeS001G023082P04LogP2_exact hBridge19
theorem q11EdgeS001G023082P04LogP4_exact : (q11EdgeS001G023082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P04LogP4 := by
  have hBridge1 : q11EdgeS001G023082P04LogP4 = N3.frac (212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841) (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841) := rfl
  have hBridge2 : q11EdgeS001G023082P04LogP3 = N3.frac (1759029999933458250932662256343671952463740091498499641533030300207481) (40295869236730883411663062578395921472436069875220458503839123370966075769) := rfl
  have hBridge3 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt4 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge8 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge10 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge9.trans hBridge8
  have hInt11 : (40295869236730883411663062578395921472436069875220458503839123370966075769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1759029999933458250932662256343671952463740091498499641533030300207481 : Int) * (120714029952202604323561 : Int) * (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 : Int) = (212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841 : Int) * 40295869236730883411663062578395921472436069875220458503839123370966075769 * 3428363342877033427411689 := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogP3 * (q11EdgeS001G023082P04LogY ^ 2)) = N3.frac (212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841) (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841 : Int) * 138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 = (212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841 : Int) * 138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 := rfl
  have hBridge19 : (q11EdgeS001G023082P04LogP3 * (q11EdgeS001G023082P04LogY ^ 2)) = q11EdgeS001G023082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 3 q11EdgeS001G023082P04LogP3 q11EdgeS001G023082P04LogP4 q11EdgeS001G023082P04LogP3_exact hBridge19
theorem q11EdgeS001G023082P04LogP5_exact : (q11EdgeS001G023082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P04LogP5 := by
  have hBridge1 : q11EdgeS001G023082P04LogP5 = N3.frac (25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801) (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449) := rfl
  have hBridge2 : q11EdgeS001G023082P04LogP4 = N3.frac (212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841) (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841) := rfl
  have hBridge3 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt4 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge8 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge10 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge9.trans hBridge8
  have hInt11 : (138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212339600098790424393286947731311564309177627236164910499697652623288613833482965445956759841 : Int) * (120714029952202604323561 : Int) * (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 : Int) = (25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801 : Int) * 138148880960574504915044866064693386541720671140387065019136011103428515659735254591897383130263841 * 3428363342877033427411689 := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogP4 * (q11EdgeS001G023082P04LogY ^ 2)) = N3.frac (25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801) (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801 : Int) * 473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 = (25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801 : Int) * 473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 := rfl
  have hBridge19 : (q11EdgeS001G023082P04LogP4 * (q11EdgeS001G023082P04LogY ^ 2)) = q11EdgeS001G023082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 4 q11EdgeS001G023082P04LogP4 q11EdgeS001G023082P04LogP5 q11EdgeS001G023082P04LogP4_exact hBridge19
theorem q11EdgeS001G023082P04LogP6_exact : (q11EdgeS001G023082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P04LogP6 := by
  have hBridge1 : q11EdgeS001G023082P04LogP6 = N3.frac (3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361) (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361) := rfl
  have hBridge2 : q11EdgeS001G023082P04LogP5 = N3.frac (25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801) (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449) := rfl
  have hBridge3 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hInt4 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge8 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge10 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge9.trans hBridge8
  have hInt11 : (473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25632368846364110370225260718876708638136515025740899667102279927399388452440385178086011508050139163662041134913801 : Int) * (120714029952202604323561 : Int) * (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 : Int) = (3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361 : Int) * 473624559344716566472480727689742706986915252909568863701544536100418780413122340081638316980415758859267547649928297437449 * 3428363342877033427411689 := rfl
  have hBridge15 : (q11EdgeS001G023082P04LogP5 * (q11EdgeS001G023082P04LogY ^ 2)) = N3.frac (3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361) (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361 : Int) * 1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 = (3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361 : Int) * 1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 := rfl
  have hBridge19 : (q11EdgeS001G023082P04LogP5 * (q11EdgeS001G023082P04LogY ^ 2)) = q11EdgeS001G023082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04LogY ^ 2) 5 q11EdgeS001G023082P04LogP5 q11EdgeS001G023082P04LogP6 q11EdgeS001G023082P04LogP5_exact hBridge19
def q11EdgeS001G023082P04LogPositive : QI := ⟨((1106664551365 : Rat) / 1099511627776), ((1106664552997 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P04LogPositive_exact : logPos q11EdgeS001G023082P04LogArgument q11EdgeS001G023082P04LogK = q11EdgeS001G023082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P04LogArgument q11EdgeS001G023082P04LogK q11EdgeS001G023082P04LogDown q11EdgeS001G023082P04LogUp q11EdgeS001G023082P04LogY q11EdgeS001G023082P04LogH0 q11EdgeS001G023082P04LogP6 q11EdgeS001G023082P04LogPositive
    q11EdgeS001G023082P04LogDown_exact q11EdgeS001G023082P04LogUp_exact q11EdgeS001G023082P04LogY_exact q11EdgeS001G023082P04LogH0_exact q11EdgeS001G023082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P04LogDown = N3.frac (752072381357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082P04LogUp = N3.frac (376036190679) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G023082P04LogY = N3.frac (-347439246419) (1851584009133) := rfl
  have hBridge7 : q11EdgeS001G023082P04LogH0 = N3.frac (20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812) (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985) := rfl
  have hBridge8 : q11EdgeS001G023082P04LogP6 = N3.frac (3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361) (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (752072381357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 752072381356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1851584009133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1851584009132 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-347439246419 : Int) * 1 < (0 : Int) * 1851584009133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347439246418 rfl
  have hBridge16 : q11EdgeS001G023082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082P04LogY) = N3.frac (347439246419) (1851584009133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-347439246419) (1851584009133))
  have hInt18 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-347439246419 : Int) * (20503554416814137450506824289975687826196302473016682274731144363155276754542505692050075736032017624259357764210538707180812 : Int) * (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 : Int) = (-7123739495488862938589576940925997714164835578389102171148143523364169024681636212749896392938840968628797954606226256880931825256512228 : Int) * 1851584009133 * 20260606149746208676878342240061215798884708041131556947232738488740136717672455659047861337495563017868667316135821612601985 := rfl
  have hBridge22 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0) = N3.frac (-7123739495488862938589576940925997714164835578389102171148143523364169024681636212749896392938840968628797954606226256880931825256512228) (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7123739495488862938589576940925997714164835578389102171148143523364169024681636212749896392938840968628797954606226256880931825256512228 : Int) * (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 : Int) = (-14247478990977725877179153881851995428329671156778204342296287046728338049363272425499792785877681937257595909212452513761863650513024456 : Int) * 1 * 37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) = N3.frac (-14247478990977725877179153881851995428329671156778204342296287046728338049363272425499792785877681937257595909212452513761863650513024456) (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3006522639496474251454261258127324800238645175303353178787510204890850186825128135951990082291930446171562573325394624769394936115853721610135668249049005450013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (347439246419 : Int) * (3094186540665902134280589581921359092562331284419572747560375595683482990624063205169183406073665595002332823516766308967919319391648365361 : Int) * (3006522639496474251454261258127324800238645175303353178787510204890850186825128135951990082291930446171562573325394624769394936115853721610135668249049005450013 : Int) = (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259 : Int) * 1851584009133 * 1623757077543714388462806844462098338377465484094678347053556771526820383234396914140672562219790155573940519289751835237338098024850545451448941361 := rfl
  have hBridge32 : ((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) = N3.frac (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259) (3006522639496474251454261258127324800238645175303353178787510204890850186825128135951990082291930446171562573325394624769394936115853721610135668249049005450013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1851584009133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-347439246419 : Int) * (-347439246419 : Int) * (3428363342877033427411689 : Int) = (120714029952202604323561 : Int) * 1851584009133 * 1851584009133 := rfl
  have hBridge37 : (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) = N3.frac (120714029952202604323561) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082P04LogY ^ 2) = (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogY) := pow_two q11EdgeS001G023082P04LogY
  have hBridge39 : (q11EdgeS001G023082P04LogY ^ 2) = N3.frac (120714029952202604323561) (3428363342877033427411689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3428363342877033427411689 - (120714029952202604323561 : Int) * 1) * (3428363342877033427411689 : Int) = (3307649312924830823088128 : Int) * 1 * 3428363342877033427411689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2)) = N3.frac (3307649312924830823088128) (3428363342877033427411689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3006522639496474251454261258127324800238645175303353178787510204890850186825128135951990082291930446171562573325394624769394936115853721610135668249049005450013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3428363342877033427411689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2900661787638343188827750787001224066425694511445854735800215947123313191587915007788385097440518216124626743329768162978808889842480232004225137885101766475776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3307649312924830823088128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259 : Int) * 3428363342877033427411689 * (2900661787638343188827750787001224066425694511445854735800215947123313191587915007788385097440518216124626743329768162978808889842480232004225137885101766475776 : Int) = (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259 : Int) * 3006522639496474251454261258127324800238645175303353178787510204890850186825128135951990082291930446171562573325394624769394936115853721610135668249049005450013 * (3307649312924830823088128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))) = N3.frac (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259) (2900661787638343188827750787001224066425694511445854735800215947123313191587915007788385097440518216124626743329768162978808889842480232004225137885101766475776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2900661787638343188827750787001224066425694511445854735800215947123313191587915007788385097440518216124626743329768162978808889842480232004225137885101766475776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259 : Int) * (1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 : Int) = (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259 : Int) * 1 * 2900661787638343188827750787001224066425694511445854735800215947123313191587915007788385097440518216124626743329768162978808889842480232004225137885101766475776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2)))) = N3.frac (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259) (1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G023082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G023082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G023082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((376036190679 : Int) * 1099511627776 - (752072381357 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G023082P04LogUp - q11EdgeS001G023082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (752072381357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (752072381357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (752072381357 : Int) = (1 : Int) * 1099511627776 * (752072381357 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082P04LogUp - q11EdgeS001G023082P04LogDown) / q11EdgeS001G023082P04LogDown) = N3.frac (1) (752072381357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14247478990977725877179153881851995428329671156778204342296287046728338049363272425499792785877681937257595909212452513761863650513024456 : Int) * 1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 - (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259 : Int) * 37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005) * (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) = (-19278680803934006778188741858415669374688813992650752862817901767597003021267169599615966930836881106210042122089135244610151358941053435963131634727073617834761 : Int) * 37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 * 1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) = N3.frac (-19278680803934006778188741858415669374688813992650752862817901767597003021267169599615966930836881106210042122089135244610151358941053435963131634727073617834761) (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-19278680803934006778188741858415669374688813992650752862817901767597003021267169599615966930836881106210042122089135244610151358941053435963131634727073617834761 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080) * (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 : Int) = (4872494992365654691778152147538826730730493885301795138482116309650078722019184284686773718502437363239039962953836555303431856482898630906295549024559968349354787992688031047 : Int) * 50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) + ((q11EdgeS001G023082P04LogK : Rat) * L2.lo)) = N3.frac (4872494992365654691778152147538826730730493885301795138482116309650078722019184284686773718502437363239039962953836555303431856482898630906295549024559968349354787992688031047) (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14247478990977725877179153881851995428329671156778204342296287046728338049363272425499792785877681937257595909212452513761863650513024456 : Int) * 1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 + (1075041839968773535983251791041779269240150049244564711226326217668867559507628962531806868007834041928617768749693807799542009975825681583259022892259 : Int) * 37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005) * (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) = (-19278680728681077980374594339588044001764265145840249415698371981754167784446440434081939553610400345661659187085891432131584812973112737655333923898942015376631 : Int) * 37514214362211800012401232284151405872241227144844571278239492461012017921918504781505012820809502150224315546074567723016492582133929005 * 1450330893819171594413875393500612033212847255722927367900107973561656595793957503894192548720259108062313371664884081489404444921240116002112568942550883237888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) = N3.frac (-19278680728681077980374594339588044001764265145840249415698371981754167784446440434081939553610400345661659187085891432131584812973112737655333923898942015376631) (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (752072381357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19278680728681077980374594339588044001764265145840249415698371981754167784446440434081939553610400345661659187085891432131584812973112737655333923898942015376631 : Int) * 752072381357 + (1 : Int) * 50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080) * (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) = (-19278680728613582374177648949577536310299432354288096475559776653857097665851826136559277026237644428790494087806471107872239505235315515302809060098335882579191 : Int) * 50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 * 752072381357 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) + ((q11EdgeS001G023082P04LogUp - q11EdgeS001G023082P04LogDown) / q11EdgeS001G023082P04LogDown)) = N3.frac (-19278680728613582374177648949577536310299432354288096475559776653857097665851826136559277026237644428790494087806471107872239505235315515302809060098335882579191) (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-19278680728613582374177648949577536310299432354288096475559776653857097665851826136559277026237644428790494087806471107872239505235315515302809060098335882579191 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080) * (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 : Int) = (4872494999548770117280225060842724118807119033684716283881498368903820012223075182552641892702954417099908561194982859844282857242240806043298578444766471585717043072527600313 : Int) * 50761581283671005804485638772521421162449653950302457876503779074657980852788512636296739205209068782180968008270942852129155572243404060073939912989280913326080 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) + ((q11EdgeS001G023082P04LogUp - q11EdgeS001G023082P04LogDown) / q11EdgeS001G023082P04LogDown)) + ((q11EdgeS001G023082P04LogK : Rat) * L2.hi)) = N3.frac (4872494999548770117280225060842724118807119033684716283881498368903820012223075182552641892702954417099908561194982859844282857242240806043298578444766471585717043072527600313) (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106664551365 : Int) * 4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 ≤ (4872494992365654691778152147538826730730493885301795138482116309650078722019184284686773718502437363239039962953836555303431856482898630906295549024559968349354787992688031047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345738405059061593333170253363195138567614598072543664671959279432114015798083150753377222685662655266220560639405138603557854199938846876177916858776865179796602239395561472 rfl
  have hInt115 : (4872494992365654691778152147538826730730493885301795138482116309650078722019184284686773718502437363239039962953836555303431856482898630906295549024559968349354787992688031047 : Int) * 1099511627776 < ((1106664551365 : Int)+1) * 4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4495263227981462489278451486264778528810777998201112977908433469844808291482315469498921056619706605729736623987264063450385357569489793496474128676242142820203397760604438527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) + ((q11EdgeS001G023082P04LogK : Rat) * L2.lo))) = N3.frac (1106664551365) 1099511627776 := root129_rdn_cert (1106664551365 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106664552997 : Int)-1) * 4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 < (4872494999548770117280225060842724118807119033684716283881498368903820012223075182552641892702954417099908561194982859844282857242240806043298578444766471585717043072527600313 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2591008912643333822784856249143034359492452811663501210663355018834314882678814245898516987039895852226196320420040721805106482116503087135161528716449972820326246833757093887 rfl
  have hInt119 : (4872494999548770117280225060842724118807119033684716283881498368903820012223075182552641892702954417099908561194982859844282857242240806043298578444766471585717043072527600313 : Int) * 1099511627776 ≤ (1106664552997 : Int) * 4841001633040524082611621739627973667378392596273656642580392749276922307280398620252298279305369260995957184626669202053943211769428640372652045535019008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2249992720397190259826765490484939307885939784610155431917037730442607424601584374353781292265473408769760864206628480248836729652925553237490516818569035179673753166242906112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) + ((q11EdgeS001G023082P04LogUp - q11EdgeS001G023082P04LogDown) / q11EdgeS001G023082P04LogDown)) + ((q11EdgeS001G023082P04LogK : Rat) * L2.hi))) = N3.frac (1106664552997) 1099511627776 := root129_rup_cert (1106664552997 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082P04LogPositive.lo = N3.frac (1106664551365) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G023082P04LogPositive.hi = N3.frac (1106664552997) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106664551365 : Int) * 1099511627776 = (1106664551365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) + ((q11EdgeS001G023082P04LogK : Rat) * L2.lo))) = q11EdgeS001G023082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106664552997 : Int) * 1099511627776 = (1106664552997 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082P04LogY * q11EdgeS001G023082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P04LogY) * q11EdgeS001G023082P04LogP6) / ((1 : Rat) - (q11EdgeS001G023082P04LogY ^ 2))))) + ((q11EdgeS001G023082P04LogUp - q11EdgeS001G023082P04LogDown) / q11EdgeS001G023082P04LogDown)) + ((q11EdgeS001G023082P04LogK : Rat) * L2.hi))) = q11EdgeS001G023082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082P04LogValue : QI := ⟨((1106664551365 : Rat) / 1099511627776), ((1106664552997 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G023082P04LogValue_exact : logI q11EdgeS001G023082P04LogArgument = q11EdgeS001G023082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P04LogArgument q11EdgeS001G023082P04LogK q11EdgeS001G023082P04LogPositive q11EdgeS001G023082P04LogValue q11EdgeS001G023082P04LogK_exact q11EdgeS001G023082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P04LogArgument = N3.frac (268460884205803723639348045221428371875161) (98120829558513495592165638154404025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98120829558513495592165638154404025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98120829558513495592165638154404024999999 rfl
  have hInt7 : (0 : Int) * 98120829558513495592165638154404025000000 < (268460884205803723639348045221428371875161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268460884205803723639348045221428371875160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P04LogPositive.lo = N3.frac (1106664551365) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P04LogPositive.hi = N3.frac (1106664552997) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G023082P04LogValue.lo = N3.frac (1106664551365) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P04LogValue.hi = N3.frac (1106664552997) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1106664551365 : Int) * 1099511627776 = (1106664551365 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P04LogPositive.lo = q11EdgeS001G023082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1106664552997 : Int) * 1099511627776 = (1106664552997 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G023082P04LogPositive.hi = q11EdgeS001G023082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P04AtanMagnitude : Rat := ((516956650710779334619 : Rat) / 34881305762500000000)
def q11EdgeS001G023082P04AtanReduced : Rat := ((34881305762500000000 : Rat) / 516956650710779334619)
def q11EdgeS001G023082P04AtanRatio : Rat := ((34881305762500000000 : Rat) / 516956650710779334619)
def q11EdgeS001G023082P04AtanDown : Rat := ((74188814913 : Rat) / 1099511627776)
def q11EdgeS001G023082P04AtanUp : Rat := ((37094407457 : Rat) / 549755813888)
def q11EdgeS001G023082P04AtanIndex : Nat := 0
theorem q11EdgeS001G023082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P04AtanArgument = q11EdgeS001G023082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P04AtanArgument = N3.frac (516956650710779334619) (34881305762500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (0 : Int) * 34881305762500000000 ≤ (516956650710779334619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516956650710779334619 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P04AtanMagnitude = N3.frac (516956650710779334619) (34881305762500000000) := rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516956650710779334619 : Int) * 34881305762500000000 = (516956650710779334619 : Int) * 34881305762500000000 := rfl
  have hBridge11 : q11EdgeS001G023082P04AtanArgument = q11EdgeS001G023082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P04AtanMagnitude = q11EdgeS001G023082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P04AtanMagnitude = N3.frac (516956650710779334619) (34881305762500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt5 : (1 : Int) * 34881305762500000000 < (516956650710779334619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482075344948279334618 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34881305762500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34881305762500000000 * (516956650710779334619 : Int) = (34881305762500000000 : Int) * 1 * (516956650710779334619 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P04AtanMagnitude) = N3.frac (34881305762500000000) (516956650710779334619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P04AtanReduced = N3.frac (34881305762500000000) (516956650710779334619) := rfl
  have hInt14 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34881305762500000000 : Int) * 516956650710779334619 = (34881305762500000000 : Int) * 516956650710779334619 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P04AtanMagnitude) = q11EdgeS001G023082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P04AtanIndex_exact : atIdx q11EdgeS001G023082P04AtanReduced = q11EdgeS001G023082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P04AtanReduced = N3.frac (34881305762500000000) (516956650710779334619) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (516956650710779334619 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 516956650710779334618 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34881305762500000000 : Int) * 8 < (1 : Int) * 516956650710779334619 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 237906204610779334618 rfl
  have hBridge13 : q11EdgeS001G023082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P04AtanIndex]
theorem q11EdgeS001G023082P04AtanRatio_exact : (q11EdgeS001G023082P04AtanReduced - (q11EdgeS001G023082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P04AtanReduced * ((q11EdgeS001G023082P04AtanIndex : Rat) / 4)) = q11EdgeS001G023082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P04AtanReduced = N3.frac (34881305762500000000) (516956650710779334619) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34881305762500000000 : Int) * 1 - (0 : Int) * 516956650710779334619) * (516956650710779334619 : Int) = (34881305762500000000 : Int) * 516956650710779334619 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P04AtanReduced - ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (34881305762500000000) (516956650710779334619) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34881305762500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 516956650710779334619 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P04AtanReduced * ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P04AtanReduced * ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34881305762500000000 : Int) * 1 * (516956650710779334619 : Int) = (34881305762500000000 : Int) * 516956650710779334619 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P04AtanReduced - ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P04AtanReduced * ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34881305762500000000) (516956650710779334619) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P04AtanRatio = N3.frac (34881305762500000000) (516956650710779334619) := rfl
  have hInt35 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (516956650710779334619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34881305762500000000 : Int) * 516956650710779334619 = (34881305762500000000 : Int) * 516956650710779334619 := rfl
  have hBridge38 : ((q11EdgeS001G023082P04AtanReduced - ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P04AtanReduced * ((q11EdgeS001G023082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P04AtanDown_exact : rdn q11EdgeS001G023082P04AtanRatio = q11EdgeS001G023082P04AtanDown := by
  have hBridge1 : q11EdgeS001G023082P04AtanRatio = N3.frac (34881305762500000000) (516956650710779334619) := rfl
  have hInt2 : 0 < (516956650710779334619 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74188814913 : Int) * 516956650710779334619 ≤ (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252345909165715626853 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 < ((74188814913 : Int)+1) * 516956650710779334619 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 264610741545063707765 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P04AtanRatio) = N3.frac (74188814913) 1099511627776 := root129_rdn_cert (74188814913 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74188814913 : Int) * 1099511627776 = (74188814913 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P04AtanRatio) = q11EdgeS001G023082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P04AtanUp_exact : rup q11EdgeS001G023082P04AtanRatio = q11EdgeS001G023082P04AtanUp := by
  have hBridge1 : q11EdgeS001G023082P04AtanRatio = N3.frac (34881305762500000000) (516956650710779334619) := rfl
  have hInt2 : 0 < (516956650710779334619 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74188814914 : Int)-1) * 516956650710779334619 < (34881305762500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252345909165715626852 rfl
  have hInt4 : (34881305762500000000 : Int) * 1099511627776 ≤ (74188814914 : Int) * 516956650710779334619 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 264610741545063707766 rfl
  have hBridge5 : (rup q11EdgeS001G023082P04AtanRatio) = N3.frac (74188814914) 1099511627776 := root129_rup_cert (74188814914 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P04AtanUp = N3.frac (37094407457) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74188814914 : Int) * 549755813888 = (37094407457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P04AtanRatio) = q11EdgeS001G023082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P04AtanH0 : Rat := ((992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G023082P04AtanH1 : Rat := ((820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G023082P04AtanH2 : Rat := ((135606360612051459972659997149894221237186498559360729437282875013006878557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G023082P04AtanH3 : Rat := ((16019802223225356835139290361795547967796414381831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G023082P04AtanH4 : Rat := ((13248648193437162580989815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G023082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P04AtanP1 : Rat := ((5503980258195371197569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G023082P04AtanP2 : Rat := ((30293798682604384992841357090443545231509761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G023082P04AtanP3 : Rat := ((166736469894799478752364913975631740844550888955564419360482971009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G023082P04AtanP4 : Rat := ((917714238622163171723481446942711897920897177779904962050543414015506027482259438277121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G023082P04AtanP5 : Rat := ((5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G023082P04AtanP6 : Rat := ((27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G023082P04AtanH6_exact : hsum (-q11EdgeS001G023082P04AtanDown ^ 2) 6 0 = q11EdgeS001G023082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge8 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (-5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P04AtanH5_exact : hsum (-q11EdgeS001G023082P04AtanDown ^ 2) 5 1 = q11EdgeS001G023082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge8 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (-5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5503980258195371197569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH6)) = q11EdgeS001G023082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P04AtanDown ^ 2) 5 0 q11EdgeS001G023082P04AtanH6 q11EdgeS001G023082P04AtanH5 q11EdgeS001G023082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f8b9044c0a45a96e : q11EdgeS001G023082P04AtanH4 = N3.frac (13248648193437162580989815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanH4_exact : hsum (-q11EdgeS001G023082P04AtanDown ^ 2) 4 2 = q11EdgeS001G023082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge8 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (-5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P04AtanH4 = N3.frac (13248648193437162580989815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8b9044c0a45a96e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5503980258195371197569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5503980258195371197569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH5) = N3.frac (-5503980258195371197569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5503980258195371197569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13248648193437162580989815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH5)) = N3.frac (13248648193437162580989815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13248648193437162580989815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13248648193437162580989815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH5)) = q11EdgeS001G023082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P04AtanDown ^ 2) 4 1 q11EdgeS001G023082P04AtanH5 q11EdgeS001G023082P04AtanH4 q11EdgeS001G023082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ebc094af82f3675c : q11EdgeS001G023082P04AtanH3 = N3.frac (16019802223225356835139290361795547967796414381831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanH3_exact : hsum (-q11EdgeS001G023082P04AtanDown ^ 2) 3 3 = q11EdgeS001G023082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge8 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (-5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P04AtanH3 = N3.frac (16019802223225356835139290361795547967796414381831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebc094af82f3675c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P04AtanH4 = N3.frac (13248648193437162580989815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f8b9044c0a45a96e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5503980258195371197569 : Int) * (13248648193437162580989815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-8102255344939323585891828297652178345549084415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH4) = N3.frac (-8102255344939323585891828297652178345549084415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-8102255344939323585891828297652178345549084415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16019802223225356835139290361795547967796414381831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH4)) = N3.frac (16019802223225356835139290361795547967796414381831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16019802223225356835139290361795547967796414381831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16019802223225356835139290361795547967796414381831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH4)) = q11EdgeS001G023082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P04AtanDown ^ 2) 3 2 q11EdgeS001G023082P04AtanH4 q11EdgeS001G023082P04AtanH3 q11EdgeS001G023082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_433219460e0fab13 : q11EdgeS001G023082P04AtanH2 = N3.frac (135606360612051459972659997149894221237186498559360729437282875013006878557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanH2_exact : hsum (-q11EdgeS001G023082P04AtanDown ^ 2) 2 4 = q11EdgeS001G023082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge8 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (-5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P04AtanH2 = N3.frac (135606360612051459972659997149894221237186498559360729437282875013006878557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_433219460e0fab13
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P04AtanH3 = N3.frac (16019802223225356835139290361795547967796414381831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ebc094af82f3675c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5503980258195371197569 : Int) * (16019802223225356835139290361795547967796414381831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-88172675176826681050782081462100896305952300012386067616160497304968839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH3) = N3.frac (-88172675176826681050782081462100896305952300012386067616160497304968839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-88172675176826681050782081462100896305952300012386067616160497304968839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135606360612051459972659997149894221237186498559360729437282875013006878557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH3)) = N3.frac (135606360612051459972659997149894221237186498559360729437282875013006878557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135606360612051459972659997149894221237186498559360729437282875013006878557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135606360612051459972659997149894221237186498559360729437282875013006878557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH3)) = q11EdgeS001G023082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P04AtanDown ^ 2) 2 3 q11EdgeS001G023082P04AtanH3 q11EdgeS001G023082P04AtanH2 q11EdgeS001G023082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ec43aeeaea28d01d : q11EdgeS001G023082P04AtanH1 = N3.frac (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanH1_exact : hsum (-q11EdgeS001G023082P04AtanDown ^ 2) 1 5 = q11EdgeS001G023082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge8 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (-5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P04AtanH1 = N3.frac (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec43aeeaea28d01d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P04AtanH2 = N3.frac (135606360612051459972659997149894221237186498559360729437282875013006878557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_433219460e0fab13
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5503980258195371197569 : Int) * (135606360612051459972659997149894221237186498559360729437282875013006878557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-746374731694453609640348009608067512119393784339648654943024592178302699564638028021315636627933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH2) = N3.frac (-746374731694453609640348009608067512119393784339648654943024592178302699564638028021315636627933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-746374731694453609640348009608067512119393784339648654943024592178302699564638028021315636627933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH2)) = N3.frac (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH2)) = q11EdgeS001G023082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P04AtanDown ^ 2) 1 4 q11EdgeS001G023082P04AtanH2 q11EdgeS001G023082P04AtanH1 q11EdgeS001G023082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_70097c13ca30ed94 : q11EdgeS001G023082P04AtanH0 = N3.frac (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanH0_exact : hsum (-q11EdgeS001G023082P04AtanDown ^ 2) 0 6 = q11EdgeS001G023082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge8 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (-5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P04AtanH0 = N3.frac (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70097c13ca30ed94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P04AtanH1 = N3.frac (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ec43aeeaea28d01d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5503980258195371197569 : Int) * (820115884634467020893162312846453361585683059754292370464781945235019686326852697674776456560697961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1504633879486846350624811521594143984183214854266653405995751466051416592521121650850326689260218511349161268526355485603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH1) = N3.frac (-1504633879486846350624811521594143984183214854266653405995751466051416592521121650850326689260218511349161268526355485603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1504633879486846350624811521594143984183214854266653405995751466051416592521121650850326689260218511349161268526355485603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH1)) = N3.frac (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P04AtanDown ^ 2)) * q11EdgeS001G023082P04AtanH1)) = q11EdgeS001G023082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P04AtanDown ^ 2) 0 5 q11EdgeS001G023082P04AtanH1 q11EdgeS001G023082P04AtanH0 q11EdgeS001G023082P04AtanH1_exact hBridge33
theorem q11EdgeS001G023082P04AtanP0_exact : (q11EdgeS001G023082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0efc4bc59a3a97b9 : q11EdgeS001G023082P04AtanP1 = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanP1_exact : (q11EdgeS001G023082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P04AtanP1 = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0efc4bc59a3a97b9
  have hBridge2 : q11EdgeS001G023082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge10 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5503980258195371197569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04AtanP0 * (q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5503980258195371197569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5503980258195371197569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P04AtanP0 * (q11EdgeS001G023082P04AtanDown ^ 2)) = q11EdgeS001G023082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04AtanDown ^ 2) 0 q11EdgeS001G023082P04AtanP0 q11EdgeS001G023082P04AtanP1 q11EdgeS001G023082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c22d07df14fac3be : q11EdgeS001G023082P04AtanP2 = N3.frac (30293798682604384992841357090443545231509761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanP2_exact : (q11EdgeS001G023082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P04AtanP2 = N3.frac (30293798682604384992841357090443545231509761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c22d07df14fac3be
  have hBridge2 : q11EdgeS001G023082P04AtanP1 = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0efc4bc59a3a97b9
  have hBridge3 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge10 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5503980258195371197569 : Int) * (5503980258195371197569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (30293798682604384992841357090443545231509761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04AtanP1 * (q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (30293798682604384992841357090443545231509761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30293798682604384992841357090443545231509761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (30293798682604384992841357090443545231509761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P04AtanP1 * (q11EdgeS001G023082P04AtanDown ^ 2)) = q11EdgeS001G023082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04AtanDown ^ 2) 1 q11EdgeS001G023082P04AtanP1 q11EdgeS001G023082P04AtanP2 q11EdgeS001G023082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30f2ea159a679500 : q11EdgeS001G023082P04AtanP3 = N3.frac (166736469894799478752364913975631740844550888955564419360482971009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanP3_exact : (q11EdgeS001G023082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P04AtanP3 = N3.frac (166736469894799478752364913975631740844550888955564419360482971009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30f2ea159a679500
  have hBridge2 : q11EdgeS001G023082P04AtanP2 = N3.frac (30293798682604384992841357090443545231509761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c22d07df14fac3be
  have hBridge3 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge10 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30293798682604384992841357090443545231509761 : Int) * (5503980258195371197569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (166736469894799478752364913975631740844550888955564419360482971009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04AtanP2 * (q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (166736469894799478752364913975631740844550888955564419360482971009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166736469894799478752364913975631740844550888955564419360482971009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (166736469894799478752364913975631740844550888955564419360482971009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P04AtanP2 * (q11EdgeS001G023082P04AtanDown ^ 2)) = q11EdgeS001G023082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04AtanDown ^ 2) 2 q11EdgeS001G023082P04AtanP2 q11EdgeS001G023082P04AtanP3 q11EdgeS001G023082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6100406554e9956 : q11EdgeS001G023082P04AtanP4 = N3.frac (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanP4_exact : (q11EdgeS001G023082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P04AtanP4 = N3.frac (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6100406554e9956
  have hBridge2 : q11EdgeS001G023082P04AtanP3 = N3.frac (166736469894799478752364913975631740844550888955564419360482971009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_30f2ea159a679500
  have hBridge3 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge10 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (166736469894799478752364913975631740844550888955564419360482971009 : Int) * (5503980258195371197569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04AtanP3 * (q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P04AtanP3 * (q11EdgeS001G023082P04AtanDown ^ 2)) = q11EdgeS001G023082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04AtanDown ^ 2) 3 q11EdgeS001G023082P04AtanP3 q11EdgeS001G023082P04AtanP4 q11EdgeS001G023082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6cf8968eecb4a48a : q11EdgeS001G023082P04AtanP5 = N3.frac (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanP5_exact : (q11EdgeS001G023082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P04AtanP5 = N3.frac (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cf8968eecb4a48a
  have hBridge2 : q11EdgeS001G023082P04AtanP4 = N3.frac (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b6100406554e9956
  have hBridge3 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge10 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (917714238622163171723481446942711897920897177779904962050543414015506027482259438277121 : Int) * (5503980258195371197569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04AtanP4 * (q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P04AtanP4 * (q11EdgeS001G023082P04AtanDown ^ 2)) = q11EdgeS001G023082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04AtanDown ^ 2) 4 q11EdgeS001G023082P04AtanP4 q11EdgeS001G023082P04AtanP5 q11EdgeS001G023082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c213377e53e63c4 : q11EdgeS001G023082P04AtanP6 = N3.frac (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanP6_exact : (q11EdgeS001G023082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P04AtanP6 = N3.frac (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9c213377e53e63c4
  have hBridge2 : q11EdgeS001G023082P04AtanP5 = N3.frac (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cf8968eecb4a48a
  have hBridge3 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74188814913 : Int) * (74188814913 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5503980258195371197569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P04AtanDown ^ 2) = (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanDown) := pow_two q11EdgeS001G023082P04AtanDown
  have hBridge10 : (q11EdgeS001G023082P04AtanDown ^ 2) = N3.frac (5503980258195371197569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5051081052041182148246440770366904711145479869381863743096202478052085845845796585236190369435372367863518849 : Int) * (5503980258195371197569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P04AtanP5 * (q11EdgeS001G023082P04AtanDown ^ 2)) = N3.frac (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P04AtanP5 * (q11EdgeS001G023082P04AtanDown ^ 2)) = q11EdgeS001G023082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P04AtanDown ^ 2) 5 q11EdgeS001G023082P04AtanP5 q11EdgeS001G023082P04AtanP6 q11EdgeS001G023082P04AtanP5_exact hBridge19
def q11EdgeS001G023082P04AtanSeries : QI := ⟨((1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Rat) / (5005 * 2 ^ 520)), ((1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G023082P04AtanShifted : QI := ⟨((1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Rat) / (5005 * 2 ^ 520)), ((1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G023082P04AtanPositive : QI := ⟨((492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923 : Rat) / (95462799072265625 * 2 ^ 520)), ((492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G023082P04AtanValue : QI := ⟨((1653032293299 : Rat) / 1099511627776), ((1653032293301 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b4640b1a35d3c114 : q11EdgeS001G023082P04AtanSeries.lo = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb12fd63fbdad9d5 : q11EdgeS001G023082P04AtanSeries.hi = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanSeries_exact : atser q11EdgeS001G023082P04AtanRatio = q11EdgeS001G023082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P04AtanRatio q11EdgeS001G023082P04AtanDown q11EdgeS001G023082P04AtanUp q11EdgeS001G023082P04AtanH0 q11EdgeS001G023082P04AtanP6 q11EdgeS001G023082P04AtanSeries
    q11EdgeS001G023082P04AtanDown_exact q11EdgeS001G023082P04AtanUp_exact q11EdgeS001G023082P04AtanH0_exact q11EdgeS001G023082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P04AtanDown = N3.frac (74188814913) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G023082P04AtanUp = N3.frac (37094407457) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G023082P04AtanH0 = N3.frac (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_70097c13ca30ed94
  have hBridge7 : q11EdgeS001G023082P04AtanP6 = N3.frac (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9c213377e53e63c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74188814913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74188814913 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (74188814913 : Int) * (992661569183972960666904069699565427632753515384984399033808100802097917883962738281563134323592846591473559940981429464157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (73644385427437914424913575071667511027180046289446705519311725219966889271995984201359547052657187144945634862394682474086508440573341 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanH0) = N3.frac (73644385427437914424913575071667511027180046289446705519311725219966889271995984201359547052657187144945634862394682474086508440573341) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74188814913 : Int) * (27801050392979372901085809487075126173360322867954397129109798649227244825369637167485093663064381416795374617165829929475534478081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2062526981991732610785462976767396001401550944508590107536025416442217476826285018628517195455552577333468757067413989265896270556101364421953 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanP6) = N3.frac (2062526981991732610785462976767396001401550944508590107536025416442217476826285018628517195455552577333468757067413989265896270556101364421953) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2062526981991732610785462976767396001401550944508590107536025416442217476826285018628517195455552577333468757067413989265896270556101364421953 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2062526981991732610785462976767396001401550944508590107536025416442217476826285018628517195455552577333468757067413989265896270556101364421953 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanP6) / (13 : Rat)) = N3.frac (2062526981991732610785462976767396001401550944508590107536025416442217476826285018628517195455552577333468757067413989265896270556101364421953) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((73644385427437914424913575071667511027180046289446705519311725219966889271995984201359547052657187144945634862394682474086508440573341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2062526981991732610785462976767396001401550944508590107536025416442217476826285018628517195455552577333468757067413989265896270556101364421953 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanH0) - ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanP6) / (13 : Rat))) = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((73644385427437914424913575071667511027180046289446705519311725219966889271995984201359547052657187144945634862394682474086508440573341 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2062526981991732610785462976767396001401550944508590107536025416442217476826285018628517195455552577333468757067413989265896270556101364421953 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1157397787167454230935291414974950595658152153455573759120154124954337554012669123087056029757082466097621315975924785986890079311347302560474544146173799954113 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanH0) + ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanP6) / (13 : Rat))) = N3.frac (1157397787167454230935291414974950595658152153455573759120154124954337554012669123087056029757082466097621315975924785986890079311347302560474544146173799954113) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37094407457 : Int) * 1099511627776 - (74188814913 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G023082P04AtanUp - q11EdgeS001G023082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1157397787167454230935291414974950595658152153455573759120154124954337554012669123087056029757082466097621315975924785986890079311347302560474544146173799954113 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanH0) + ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P04AtanUp - q11EdgeS001G023082P04AtanDown)) = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P04AtanSeries.lo = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4640b1a35d3c114
  have hBridge52 : q11EdgeS001G023082P04AtanSeries.hi = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb12fd63fbdad9d5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanH0) - ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanP6) / (13 : Rat))) = q11EdgeS001G023082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanH0) + ((q11EdgeS001G023082P04AtanDown * q11EdgeS001G023082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P04AtanUp - q11EdgeS001G023082P04AtanDown)) = q11EdgeS001G023082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2154ff834506a0de : q11EdgeS001G023082P04AtanShifted.lo = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6ce26caf86ade13a : q11EdgeS001G023082P04AtanShifted.hi = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanShifted_exact : atanS q11EdgeS001G023082P04AtanReduced = q11EdgeS001G023082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P04AtanReduced q11EdgeS001G023082P04AtanRatio q11EdgeS001G023082P04AtanIndex q11EdgeS001G023082P04AtanSeries q11EdgeS001G023082P04AtanShifted
    q11EdgeS001G023082P04AtanIndex_exact q11EdgeS001G023082P04AtanRatio_exact q11EdgeS001G023082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P04AtanSeries.lo = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4640b1a35d3c114
  have hBridge5 : q11EdgeS001G023082P04AtanSeries.hi = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb12fd63fbdad9d5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P04AtanSeries.lo) = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P04AtanSeries.hi) = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P04AtanShifted.lo = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2154ff834506a0de
  have hBridge17 : q11EdgeS001G023082P04AtanShifted.hi = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ce26caf86ade13a
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P04AtanSeries.lo) = q11EdgeS001G023082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P04AtanSeries.hi) = q11EdgeS001G023082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f341c52702ef5d4c : q11EdgeS001G023082P04AtanPositive.lo = N3.frac (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20d4dc96f3410a10 : q11EdgeS001G023082P04AtanPositive.hi = N3.frac (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G023082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P04AtanPositive_exact : atanP q11EdgeS001G023082P04AtanMagnitude = q11EdgeS001G023082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P04AtanMagnitude q11EdgeS001G023082P04AtanReduced q11EdgeS001G023082P04AtanShifted q11EdgeS001G023082P04AtanPositive
    q11EdgeS001G023082P04AtanReduced_exact q11EdgeS001G023082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P04AtanMagnitude = N3.frac (516956650710779334619) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (1 : Int) * 34881305762500000000 < (516956650710779334619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482075344948279334618 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P04AtanShifted.lo = N3.frac (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2154ff834506a0de
  have hBridge24 : q11EdgeS001G023082P04AtanShifted.hi = N3.frac (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6ce26caf86ade13a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1157397787183078582429622956093015489793266950815845492824192305564387634595594108639848956685784598143454093291579719777152719458939019678749382014131782284993 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P04AtanShifted.hi) = N3.frac (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1157397787167452642789515281340840290851660042560652679925926853339954751273098462579598873517618122139380815200440239215947137402575567820346215948123195050303 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P04AtanShifted.lo) = N3.frac (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P04AtanPositive.lo = N3.frac (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f341c52702ef5d4c
  have hBridge46 : q11EdgeS001G023082P04AtanPositive.hi = N3.frac (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20d4dc96f3410a10
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P04AtanShifted.hi) = q11EdgeS001G023082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P04AtanShifted.lo) = q11EdgeS001G023082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P04AtanValue_exact : atanI q11EdgeS001G023082P04AtanArgument = q11EdgeS001G023082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P04AtanArgument q11EdgeS001G023082P04AtanMagnitude q11EdgeS001G023082P04AtanPositive q11EdgeS001G023082P04AtanValue
    q11EdgeS001G023082P04AtanMagnitude_exact q11EdgeS001G023082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P04AtanArgument = N3.frac (516956650710779334619) (34881305762500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34881305762500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34881305762499999999 rfl
  have hInt7 : (0 : Int) * 34881305762500000000 ≤ (516956650710779334619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516956650710779334619 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P04AtanPositive.lo = N3.frac (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f341c52702ef5d4c
  have hBridge10 : q11EdgeS001G023082P04AtanPositive.hi = N3.frac (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_20d4dc96f3410a10
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1653032293299 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 264492637232441452365141035948016480111535145154931864222108460808493781518270459778757500480795846771982914430207678739991538195966411315096900346918107128901416527748661248 rfl
  have hInt13 : (492621566429083576301080383543414520932500557084978376575511639191629989071535386452353954933975027744364949449647332478096497054987142858774922709857718989344811825075249923 : Int) * 1099511627776 < ((1653032293299 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 63173762617962348823179252704426195025350723653978921205169005137929211501837463165057835761027159358820842650961084368031109184276716529541285264778430471098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P04AtanPositive.lo) = N3.frac (1653032293299) 1099511627776 := root129_rdn_cert (1653032293299 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1653032293301 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 264525944864713637730653807080801532064057592189679701596657116010997211037398128298672522363659564311070495930801336456297915140595038415699039694746607807319828135344603135 rfl
  have hInt17 : (492621566429381617448808415759955037843059599863064061266546895795204283967805067812471088880401984824371678682338447488937084712012467796492220358113163358477708868856388861 : Int) * 1099511627776 ≤ (1653032293301 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 63140454985690163457666481571641143072828276619231083830620349935425781982709794645142813878163441819733261150367426651724732239648089428939145916949929792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G023082P04AtanPositive.hi) = N3.frac (1653032293301) 1099511627776 := root129_rup_cert (1653032293301 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P04AtanValue.lo = N3.frac (1653032293299) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G023082P04AtanValue.hi = N3.frac (1653032293301) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1653032293299 : Int) * 1099511627776 = (1653032293299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P04AtanPositive.lo) = q11EdgeS001G023082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1653032293301 : Int) * 1099511627776 = (1653032293301 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P04AtanPositive.hi) = q11EdgeS001G023082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P04 : EV := ⟨⟨((-358653699451 : Rat) / 549755813888), ((-358653698777 : Rat) / 549755813888)⟩, ⟨((1106664551365 : Rat) / 2199023255552), ((1106664552997 : Rat) / 2199023255552)⟩, ⟨((1653032293299 : Rat) / 1099511627776), ((1653032293301 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G023082P04AtU_exact : edge q11EdgeS001G023082P04U q11EdgeS001G023082Y = q11EdgeS001G023082P04 := by
  refine q11Edge082_exact q11EdgeS001G023082P04U q11EdgeS001G023082Y q11EdgeS001G023082P04LogArgument q11EdgeS001G023082P04AtanArgument q11EdgeS001G023082P04LogValue q11EdgeS001G023082P04AtanValue q11EdgeS001G023082P04
    q11EdgeS001G023082P04LogArgument_exact q11EdgeS001G023082P04AtanArgument_exact q11EdgeS001G023082P04LogValue_exact q11EdgeS001G023082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P04U = N3.frac (516956650710779334619) (313242445333504405000) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (313242445333504405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313242445333504404999 rfl
  have hInt18 : (0 : Int) * 313242445333504405000 ≤ (516956650710779334619 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 516956650710779334619 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P04LogValue.lo = N3.frac (1106664551365) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P04LogValue.hi = N3.frac (1106664552997) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1106664551365 : Int) * (2199023255552 : Int) = (1106664551365 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.lo) = N3.frac (1106664551365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1106664552997 : Int) * (2199023255552 : Int) = (1106664552997 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.hi) = N3.frac (1106664552997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P04AtanValue.lo = N3.frac (1653032293299) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G023082P04AtanValue.hi = N3.frac (1653032293301) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1106664551365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092358704187 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1092358704187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (516956650710779334619 : Int) * (-1092358704187 : Int) * (688827421914352247064032706560000 : Int) = (-564702097091278486477308909349753 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.lo) - (1 : Rat))) = N3.frac (-564702097091278486477308909349753) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (1653032293299 : Int) * (2152585693482350772075102208 : Int) = (360374530361556242721796875 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.lo) = N3.frac (360374530361556242721796875) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688827421914352247064032706560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-564702097091278486477308909349753 : Int) * 2152585693482350772075102208 + (360374530361556242721796875 : Int) * 688827421914352247064032706560000) * (688827421914352247064032706560000 : Int) = (-449382247375580488806333909349753 : Int) * 688827421914352247064032706560000 * 2152585693482350772075102208 := rfl
  have hBridge57 : ((q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.lo)) = N3.frac (-449382247375580488806333909349753) (688827421914352247064032706560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1106664552997 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1092358702555 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1092358702555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (516956650710779334619 : Int) * (-1092358702555 : Int) * (137765484382870449412806541312000 : Int) = (-112940419249521046503463407050309 : Int) * 313242445333504405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.hi) - (1 : Rat))) = N3.frac (-112940419249521046503463407050309) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (1653032293301 : Int) * (2152585693482350772075102208 : Int) = (360374530361992259043828125 : Int) * 62648489066700881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.hi) = N3.frac (360374530361992259043828125) (2152585693482350772075102208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152585693482350772075102208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (137765484382870449412806541312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-112940419249521046503463407050309 : Int) * 2152585693482350772075102208 + (360374530361992259043828125 : Int) * 137765484382870449412806541312000) * (137765484382870449412806541312000 : Int) = (-89876449306353541924658407050309 : Int) * 137765484382870449412806541312000 * 2152585693482350772075102208 := rfl
  have hBridge77 : ((q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.hi)) = N3.frac (-89876449306353541924658407050309) (137765484382870449412806541312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688827421914352247064032706560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-717307398902 : Int) * 688827421914352247064032706560000 ≤ (-449382247375580488806333909349753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192916483342223093076085463580672 rfl
  have hInt80 : (-449382247375580488806333909349753 : Int) * 1099511627776 < ((-717307398902 : Int)+1) * 688827421914352247064032706560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495910938572129153987947242979327 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.lo))) = N3.frac (-717307398902) 1099511627776 := root129_rdn_cert (-717307398902 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (137765484382870449412806541312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-717307397554 : Int)-1) * 137765484382870449412806541312000 < (-89876449306353541924658407050309 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24868308489312948542871978377215 rfl
  have hInt84 : (-89876449306353541924658407050309 : Int) * 1099511627776 ≤ (-717307397554 : Int) * 137765484382870449412806541312000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112897175893557500869934562934784 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.hi))) = N3.frac (-717307397554) 1099511627776 := root129_rup_cert (-717307397554 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P04.g.lo = N3.frac (-358653699451) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-717307398902 : Int) * 549755813888 = (-358653699451 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.lo))) = q11EdgeS001G023082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P04.g.hi = N3.frac (-358653698777) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-717307397554 : Int) * 549755813888 = (-358653698777 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P04AtanValue.hi))) = q11EdgeS001G023082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P04.l.lo = N3.frac (1106664551365) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1106664551365 : Int) * 2199023255552 = (1106664551365 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.lo) = q11EdgeS001G023082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P04.l.hi = N3.frac (1106664552997) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1106664552997 : Int) * 2199023255552 = (1106664552997 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P04LogValue.hi) = q11EdgeS001G023082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P04.a.lo = N3.frac (1653032293299) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1653032293299 : Int) * 1099511627776 = (1653032293299 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G023082P04AtanValue.lo = q11EdgeS001G023082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P04.a.hi = N3.frac (1653032293301) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1653032293301 : Int) * 1099511627776 = (1653032293301 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G023082P04AtanValue.hi = q11EdgeS001G023082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P04_exact : edge (q11EdgeS001G023082X - pinnedEdge 4) q11EdgeS001G023082Y = q11EdgeS001G023082P04 := by
  rw [q11EdgeS001G023082P04U_exact]
  exact q11EdgeS001G023082P04AtU_exact

end Li2Lean.P0.Q11Data
end
